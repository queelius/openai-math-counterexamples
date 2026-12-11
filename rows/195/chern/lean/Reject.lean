import Target

-- Replacing the exceptional branch by the same line makes both rows identical.
example : Family195.HasUnitMinor 5 (.inl 0) (.inl 0) := by decide
