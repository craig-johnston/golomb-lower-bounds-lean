import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204936 : CertTree := (.conflictDup 2 4 8 11)
theorem t204936_ok : checkTreeNode 12 85 15 [1,4,14,3,7,12,13,11,9,6,2] [] [] t204936 = true := by
  decide +kernel
def t204935 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204935_ok : checkTreeNode 12 85 15 [1,4,0,3,7,12,13,11,9,6,2] [14] [] t204935 = true := by
  decide +kernel
def t204922 : CertTree := (.conflictDup 5 7 8 11)
theorem t204922_ok : checkTreeNode 12 85 15 [1,4,0,3,9,14,7,6,11,8,2] [] [] t204922 = true := by
  decide +kernel
def t204921 : CertTree := (.conflictDup 1 4 8 11)
theorem t204921_ok : checkTreeNode 12 85 15 [1,4,14,3,9,0,7,6,11,8,2] [] [] t204921 = true := by
  decide +kernel
def t204920 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204920_ok : checkTreeNode 12 85 15 [1,4,0,3,9,0,7,6,11,8,2] [14] [] t204920 = true := by
  decide +kernel
def t204919 : CertTree := (.conflictDup 5 8 8 11)
theorem t204919_ok : checkTreeNode 12 85 15 [1,4,0,3,9,11,7,6,14,8,2] [] [] t204919 = true := by
  decide +kernel
def t204918 : CertTree := (.conflictDup 1 3 5 7)
theorem t204918_ok : checkTreeNode 12 85 15 [1,4,14,3,9,11,7,6,0,8,2] [] [] t204918 = true := by
  decide +kernel
def t204917 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204917_ok : checkTreeNode 12 85 15 [1,4,0,3,9,11,7,6,0,8,2] [14] [] t204917 = true := by
  decide +kernel
def t193927 : CertTree := (.conflictDup 4 6 7 9)
theorem t193927_ok : checkTreeNode 12 85 14 [1,4,0,3,7,13,12,11,9,6,2] [] [] t193927 = true := by
  decide +kernel
def t193926 : CertTree := (.conflictDup 1 3 8 11)
theorem t193926_ok : checkTreeNode 12 85 14 [1,4,13,3,7,0,12,11,9,6,2] [] [] t193926 = true := by
  decide +kernel
def t193925 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193925_ok : checkTreeNode 12 85 14 [1,4,0,3,7,0,12,11,9,6,2] [13] [] t193925 = true := by
  decide +kernel
def t193924 : CertTree := (.branch false t204935 [(2,t204936)])
theorem t193924_ok : checkTreeNode 12 85 14 [1,4,0,3,7,12,13,11,9,6,2] [] [] t193924 = true := by
  dsimp only [t193924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204935_ok,t204936_ok]
  decide +kernel
def t193923 : CertTree := (.conflictDup 1 3 8 11)
theorem t193923_ok : checkTreeNode 12 85 14 [1,4,13,3,7,12,0,11,9,6,2] [] [] t193923 = true := by
  decide +kernel
def t193922 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t193922_ok : checkTreeNode 12 85 14 [1,4,0,3,7,12,0,11,9,6,2] [13] [] t193922 = true := by
  decide +kernel
def t193921 : CertTree := (.conflictDup 3 6 6 8)
theorem t193921_ok : checkTreeNode 12 85 14 [1,4,0,3,7,13,11,12,9,6,2] [] [] t193921 = true := by
  decide +kernel
def t193920 : CertTree := (.conflictDup 1 3 8 11)
theorem t193920_ok : checkTreeNode 12 85 14 [1,4,13,3,7,0,11,12,9,6,2] [] [] t193920 = true := by
  decide +kernel
def t193919 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193919_ok : checkTreeNode 12 85 14 [1,4,0,3,7,0,11,12,9,6,2] [13] [] t193919 = true := by
  decide +kernel
def t193918 : CertTree := (.conflictDup 4 7 7 11)
theorem t193918_ok : checkTreeNode 12 85 14 [1,4,0,3,7,12,11,13,9,6,2] [] [] t193918 = true := by
  decide +kernel
def t193917 : CertTree := (.conflictDup 1 3 8 11)
theorem t193917_ok : checkTreeNode 12 85 14 [1,4,13,3,7,12,11,0,9,6,2] [] [] t193917 = true := by
  decide +kernel
def t193916 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193916_ok : checkTreeNode 12 85 14 [1,4,0,3,7,12,11,0,9,6,2] [13] [] t193916 = true := by
  decide +kernel
def t193915 : CertTree := (.conflictDup 4 7 7 11)
theorem t193915_ok : checkTreeNode 12 85 14 [1,4,0,3,7,11,12,13,9,6,2] [] [] t193915 = true := by
  decide +kernel
def t193914 : CertTree := (.conflictDup 1 3 8 11)
theorem t193914_ok : checkTreeNode 12 85 14 [1,4,13,3,7,11,12,0,9,6,2] [] [] t193914 = true := by
  decide +kernel
def t193913 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193913_ok : checkTreeNode 12 85 14 [1,4,0,3,7,11,12,0,9,6,2] [13] [] t193913 = true := by
  decide +kernel
def t193912 : CertTree := (.conflictDup 4 6 7 9)
theorem t193912_ok : checkTreeNode 12 85 14 [1,4,0,3,7,13,12,9,11,6,2] [] [] t193912 = true := by
  decide +kernel
def t193911 : CertTree := (.conflictDup 1 3 8 10)
theorem t193911_ok : checkTreeNode 12 85 14 [1,4,13,3,7,0,12,9,11,6,2] [] [] t193911 = true := by
  decide +kernel
def t193910 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193910_ok : checkTreeNode 12 85 14 [1,4,0,3,7,0,12,9,11,6,2] [13] [] t193910 = true := by
  decide +kernel
def t193909 : CertTree := (.conflictDup 4 6 8 10)
theorem t193909_ok : checkTreeNode 12 85 14 [1,4,0,3,7,12,11,9,13,6,2] [] [] t193909 = true := by
  decide +kernel
def t193908 : CertTree := (.conflictDup 1 4 6 8)
theorem t193908_ok : checkTreeNode 12 85 14 [1,4,13,3,7,12,11,9,0,6,2] [] [] t193908 = true := by
  decide +kernel
def t193907 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193907_ok : checkTreeNode 12 85 14 [1,4,0,3,7,12,11,9,0,6,2] [13] [] t193907 = true := by
  decide +kernel
def t193906 : CertTree := (.conflictDup 4 7 7 10)
theorem t193906_ok : checkTreeNode 12 85 14 [1,4,0,3,7,13,9,12,11,6,2] [] [] t193906 = true := by
  decide +kernel
def t193905 : CertTree := (.conflictDup 1 3 8 10)
theorem t193905_ok : checkTreeNode 12 85 14 [1,4,13,3,7,0,9,12,11,6,2] [] [] t193905 = true := by
  decide +kernel
def t193904 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193904_ok : checkTreeNode 12 85 14 [1,4,0,3,7,0,9,12,11,6,2] [13] [] t193904 = true := by
  decide +kernel
def t193903 : CertTree := (.conflictDup 5 7 8 11)
theorem t193903_ok : checkTreeNode 12 85 14 [1,4,0,3,7,12,9,11,13,6,2] [] [] t193903 = true := by
  decide +kernel
def t193902 : CertTree := (.conflictDup 1 4 6 8)
theorem t193902_ok : checkTreeNode 12 85 14 [1,4,13,3,7,12,9,11,0,6,2] [] [] t193902 = true := by
  decide +kernel
def t193901 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193901_ok : checkTreeNode 12 85 14 [1,4,0,3,7,12,9,11,0,6,2] [13] [] t193901 = true := by
  decide +kernel
def t193900 : CertTree := (.conflictDup 4 7 7 10)
theorem t193900_ok : checkTreeNode 12 85 14 [1,4,0,3,7,9,13,11,12,6,2] [] [] t193900 = true := by
  decide +kernel
def t193899 : CertTree := (.conflictDup 1 4 8 11)
theorem t193899_ok : checkTreeNode 12 85 14 [1,4,13,3,7,9,0,11,12,6,2] [] [] t193899 = true := by
  decide +kernel
def t193898 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t193898_ok : checkTreeNode 12 85 14 [1,4,0,3,7,9,0,11,12,6,2] [13] [] t193898 = true := by
  decide +kernel
def t193897 : CertTree := (.conflictDup 5 7 8 11)
theorem t193897_ok : checkTreeNode 12 85 14 [1,4,0,3,7,9,12,11,13,6,2] [] [] t193897 = true := by
  decide +kernel
def t193896 : CertTree := (.conflictDup 2 5 6 8)
theorem t193896_ok : checkTreeNode 12 85 14 [1,4,13,3,7,9,12,11,0,6,2] [] [] t193896 = true := by
  decide +kernel
def t193895 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193895_ok : checkTreeNode 12 85 14 [1,4,0,3,7,9,12,11,0,6,2] [13] [] t193895 = true := by
  decide +kernel
def t193894 : CertTree := (.conflictDup 3 6 8 10)
theorem t193894_ok : checkTreeNode 12 85 14 [1,4,0,3,7,9,11,12,13,6,2] [] [] t193894 = true := by
  decide +kernel
def t193893 : CertTree := (.conflictDup 2 5 6 8)
theorem t193893_ok : checkTreeNode 12 85 14 [1,4,13,3,7,9,11,12,0,6,2] [] [] t193893 = true := by
  decide +kernel
def t193892 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193892_ok : checkTreeNode 12 85 14 [1,4,0,3,7,9,11,12,0,6,2] [13] [] t193892 = true := by
  decide +kernel
def t193869 : CertTree := (.conflictDup 5 7 7 11)
theorem t193869_ok : checkTreeNode 12 85 14 [1,4,0,3,8,13,12,6,10,7,2] [] [] t193869 = true := by
  decide +kernel
def t193868 : CertTree := (.conflictDup 1 3 8 10)
theorem t193868_ok : checkTreeNode 12 85 14 [1,4,13,3,8,0,12,6,10,7,2] [] [] t193868 = true := by
  decide +kernel
def t193867 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193867_ok : checkTreeNode 12 85 14 [1,4,0,3,8,0,12,6,10,7,2] [13] [] t193867 = true := by
  decide +kernel
def t193866 : CertTree := (.conflictDup 4 6 8 11)
theorem t193866_ok : checkTreeNode 12 85 14 [1,4,0,3,8,13,10,6,12,7,2] [] [] t193866 = true := by
  decide +kernel
def t193865 : CertTree := (.conflictDup 0 4 8 11)
theorem t193865_ok : checkTreeNode 12 85 14 [1,4,13,3,8,0,10,6,12,7,2] [] [] t193865 = true := by
  decide +kernel
def t193864 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193864_ok : checkTreeNode 12 85 14 [1,4,0,3,8,0,10,6,12,7,2] [13] [] t193864 = true := by
  decide +kernel
def t193863 : CertTree := (.conflictDup 5 7 8 11)
theorem t193863_ok : checkTreeNode 12 85 14 [1,4,0,3,8,12,10,6,13,7,2] [] [] t193863 = true := by
  decide +kernel
def t193862 : CertTree := (.conflictDup 2 4 6 8)
theorem t193862_ok : checkTreeNode 12 85 14 [1,4,13,3,8,12,10,6,0,7,2] [] [] t193862 = true := by
  decide +kernel
def t193861 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193861_ok : checkTreeNode 12 85 14 [1,4,0,3,8,12,10,6,0,7,2] [13] [] t193861 = true := by
  decide +kernel
def t193860 : CertTree := (.branch false t204920 [(2,t204921),(5,t204922)])
theorem t193860_ok : checkTreeNode 12 85 14 [1,4,0,3,9,0,7,6,11,8,2] [] [] t193860 = true := by
  dsimp only [t193860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204920_ok,t204921_ok,t204922_ok]
  decide +kernel
def t193859 : CertTree := (.branch false t204917 [(2,t204918),(8,t204919)])
theorem t193859_ok : checkTreeNode 12 85 14 [1,4,0,3,9,11,7,6,0,8,2] [] [] t193859 = true := by
  dsimp only [t193859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204917_ok,t204918_ok,t204919_ok]
  decide +kernel
def t172021 : CertTree := (.branch false t193925 [(2,t193926),(5,t193927)])
theorem t172021_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,12,11,9,6,2] [] [] t172021 = true := by
  dsimp only [t172021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193925_ok,t193926_ok,t193927_ok]
  decide +kernel
def t172020 : CertTree := (.branch false t193922 [(2,t193923),(6,t193924)])
theorem t172020_ok : checkTreeNode 12 85 13 [1,4,0,3,7,12,0,11,9,6,2] [] [] t172020 = true := by
  dsimp only [t172020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193922_ok,t193923_ok,t193924_ok]
  decide +kernel
def t172019 : CertTree := (.conflictDup 0 3 8 11)
theorem t172019_ok : checkTreeNode 12 85 13 [1,4,12,3,7,0,0,11,9,6,2] [] [] t172019 = true := by
  decide +kernel
def t172018 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t172018_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,0,11,9,6,2] [12] [] t172018 = true := by
  decide +kernel
def t172017 : CertTree := (.branch false t193919 [(2,t193920),(5,t193921)])
theorem t172017_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,11,12,9,6,2] [] [] t172017 = true := by
  dsimp only [t172017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193919_ok,t193920_ok,t193921_ok]
  decide +kernel
def t172016 : CertTree := (.branch false t193916 [(2,t193917),(7,t193918)])
theorem t172016_ok : checkTreeNode 12 85 13 [1,4,0,3,7,12,11,0,9,6,2] [] [] t172016 = true := by
  dsimp only [t172016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193916_ok,t193917_ok,t193918_ok]
  decide +kernel
def t172015 : CertTree := (.conflictDup 0 3 8 11)
theorem t172015_ok : checkTreeNode 12 85 13 [1,4,12,3,7,0,11,0,9,6,2] [] [] t172015 = true := by
  decide +kernel
def t172014 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172014_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,11,0,9,6,2] [12] [] t172014 = true := by
  decide +kernel
def t172013 : CertTree := (.conflictDup 3 6 7 9)
theorem t172013_ok : checkTreeNode 12 85 13 [1,4,0,3,7,11,0,12,9,6,2] [] [] t172013 = true := by
  decide +kernel
def t172012 : CertTree := (.branch false t193913 [(2,t193914),(7,t193915)])
theorem t172012_ok : checkTreeNode 12 85 13 [1,4,0,3,7,11,12,0,9,6,2] [] [] t172012 = true := by
  dsimp only [t172012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193913_ok,t193914_ok,t193915_ok]
  decide +kernel
def t172011 : CertTree := (.conflictDup 0 3 8 11)
theorem t172011_ok : checkTreeNode 12 85 13 [1,4,12,3,7,11,0,0,9,6,2] [] [] t172011 = true := by
  decide +kernel
def t172010 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t172010_ok : checkTreeNode 12 85 13 [1,4,0,3,7,11,0,0,9,6,2] [12] [] t172010 = true := by
  decide +kernel
def t172009 : CertTree := (.branch false t193910 [(2,t193911),(5,t193912)])
theorem t172009_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,12,9,11,6,2] [] [] t172009 = true := by
  dsimp only [t172009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193910_ok,t193911_ok,t193912_ok]
  decide +kernel
def t172008 : CertTree := (.conflictDup 4 6 8 11)
theorem t172008_ok : checkTreeNode 12 85 13 [1,4,0,3,7,12,0,9,11,6,2] [] [] t172008 = true := by
  decide +kernel
def t172007 : CertTree := (.conflictDup 1 4 8 11)
theorem t172007_ok : checkTreeNode 12 85 13 [1,4,12,3,7,0,0,9,11,6,2] [] [] t172007 = true := by
  decide +kernel
def t172006 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t172006_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,0,9,11,6,2] [12] [] t172006 = true := by
  decide +kernel
def t172005 : CertTree := (.conflictDup 6 8 8 11)
theorem t172005_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,11,9,12,6,2] [] [] t172005 = true := by
  decide +kernel
def t172004 : CertTree := (.branch false t193907 [(2,t193908),(8,t193909)])
theorem t172004_ok : checkTreeNode 12 85 13 [1,4,0,3,7,12,11,9,0,6,2] [] [] t172004 = true := by
  dsimp only [t172004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193907_ok,t193908_ok,t193909_ok]
  decide +kernel
def t172003 : CertTree := (.conflictDup 0 4 6 8)
theorem t172003_ok : checkTreeNode 12 85 13 [1,4,12,3,7,0,11,9,0,6,2] [] [] t172003 = true := by
  decide +kernel
def t172002 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t172002_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,11,9,0,6,2] [12] [] t172002 = true := by
  decide +kernel
def t172001 : CertTree := (.conflictDup 4 6 8 10)
theorem t172001_ok : checkTreeNode 12 85 13 [1,4,0,3,7,11,0,9,12,6,2] [] [] t172001 = true := by
  decide +kernel
def t172000 : CertTree := (.conflictDup 3 6 6 8)
theorem t172000_ok : checkTreeNode 12 85 13 [1,4,0,3,7,11,12,9,0,6,2] [] [] t172000 = true := by
  decide +kernel
def t171999 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t171999_ok : checkTreeNode 12 85 13 [1,4,12,3,7,11,0,9,0,6,2] [] [] t171999 = true := by
  decide +kernel
def t171998 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171998_ok : checkTreeNode 12 85 13 [1,4,0,3,7,11,0,9,0,6,2] [12] [] t171998 = true := by
  decide +kernel
def t171997 : CertTree := (.branch false t193904 [(2,t193905),(5,t193906)])
theorem t171997_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,9,12,11,6,2] [] [] t171997 = true := by
  dsimp only [t171997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193904_ok,t193905_ok,t193906_ok]
  decide +kernel
def t171996 : CertTree := (.conflictDup 4 6 8 11)
theorem t171996_ok : checkTreeNode 12 85 13 [1,4,0,3,7,12,9,0,11,6,2] [] [] t171996 = true := by
  decide +kernel
def t171995 : CertTree := (.conflictDup 1 4 8 11)
theorem t171995_ok : checkTreeNode 12 85 13 [1,4,12,3,7,0,9,0,11,6,2] [] [] t171995 = true := by
  decide +kernel
def t171994 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t171994_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,9,0,11,6,2] [12] [] t171994 = true := by
  decide +kernel
def t171993 : CertTree := (.conflictDup 6 8 8 11)
theorem t171993_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,9,11,12,6,2] [] [] t171993 = true := by
  decide +kernel
def t171992 : CertTree := (.branch false t193901 [(2,t193902),(8,t193903)])
theorem t171992_ok : checkTreeNode 12 85 13 [1,4,0,3,7,12,9,11,0,6,2] [] [] t171992 = true := by
  dsimp only [t171992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193901_ok,t193902_ok,t193903_ok]
  decide +kernel
def t171991 : CertTree := (.conflictDup 0 4 6 8)
theorem t171991_ok : checkTreeNode 12 85 13 [1,4,12,3,7,0,9,11,0,6,2] [] [] t171991 = true := by
  decide +kernel
def t171990 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t171990_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,9,11,0,6,2] [12] [] t171990 = true := by
  decide +kernel
def t171989 : CertTree := (.conflictDup 5 7 8 11)
theorem t171989_ok : checkTreeNode 12 85 13 [1,4,0,3,7,11,9,0,12,6,2] [] [] t171989 = true := by
  decide +kernel
def t171988 : CertTree := (.conflictDup 3 6 6 8)
theorem t171988_ok : checkTreeNode 12 85 13 [1,4,0,3,7,11,9,12,0,6,2] [] [] t171988 = true := by
  decide +kernel
def t171987 : CertTree := (.conflictDup 0 4 5 7)
theorem t171987_ok : checkTreeNode 12 85 13 [1,4,12,3,7,11,9,0,0,6,2] [] [] t171987 = true := by
  decide +kernel
def t171986 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t171986_ok : checkTreeNode 12 85 13 [1,4,0,3,7,11,9,0,0,6,2] [12] [] t171986 = true := by
  decide +kernel
def t171985 : CertTree := (.branch false t193898 [(2,t193899),(6,t193900)])
theorem t171985_ok : checkTreeNode 12 85 13 [1,4,0,3,7,9,0,11,12,6,2] [] [] t171985 = true := by
  dsimp only [t171985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193898_ok,t193899_ok,t193900_ok]
  decide +kernel
def t171984 : CertTree := (.branch false t193895 [(2,t193896),(8,t193897)])
theorem t171984_ok : checkTreeNode 12 85 13 [1,4,0,3,7,9,12,11,0,6,2] [] [] t171984 = true := by
  dsimp only [t171984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193895_ok,t193896_ok,t193897_ok]
  decide +kernel
def t171983 : CertTree := (.conflictDup 1 3 4 6)
theorem t171983_ok : checkTreeNode 12 85 13 [1,4,12,3,7,9,0,11,0,6,2] [] [] t171983 = true := by
  decide +kernel
def t171982 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171982_ok : checkTreeNode 12 85 13 [1,4,0,3,7,9,0,11,0,6,2] [12] [] t171982 = true := by
  decide +kernel
def t171981 : CertTree := (.conflictDup 5 7 8 11)
theorem t171981_ok : checkTreeNode 12 85 13 [1,4,0,3,7,9,11,0,12,6,2] [] [] t171981 = true := by
  decide +kernel
def t171980 : CertTree := (.branch false t193892 [(2,t193893),(8,t193894)])
theorem t171980_ok : checkTreeNode 12 85 13 [1,4,0,3,7,9,11,12,0,6,2] [] [] t171980 = true := by
  dsimp only [t171980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193892_ok,t193893_ok,t193894_ok]
  decide +kernel
def t171979 : CertTree := (.conflictDup 0 4 5 7)
theorem t171979_ok : checkTreeNode 12 85 13 [1,4,12,3,7,9,11,0,0,6,2] [] [] t171979 = true := by
  decide +kernel
def t171978 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t171978_ok : checkTreeNode 12 85 13 [1,4,0,3,7,9,11,0,0,6,2] [12] [] t171978 = true := by
  decide +kernel
def t171928 : CertTree := (.conflictDup 5 7 8 11)
theorem t171928_ok : checkTreeNode 12 85 13 [1,4,0,3,10,12,8,6,11,7,2] [] [] t171928 = true := by
  decide +kernel
def t171927 : CertTree := (.conflictDup 0 4 8 11)
theorem t171927_ok : checkTreeNode 12 85 13 [1,4,12,3,10,0,8,6,11,7,2] [] [] t171927 = true := by
  decide +kernel
def t171926 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171926_ok : checkTreeNode 12 85 13 [1,4,0,3,10,0,8,6,11,7,2] [12] [] t171926 = true := by
  decide +kernel
def t171925 : CertTree := (.conflictDup 4 6 8 11)
theorem t171925_ok : checkTreeNode 12 85 13 [1,4,0,3,10,11,8,6,12,7,2] [] [] t171925 = true := by
  decide +kernel
def t171924 : CertTree := (.conflictDup 2 5 5 8)
theorem t171924_ok : checkTreeNode 12 85 13 [1,4,12,3,10,11,8,6,0,7,2] [] [] t171924 = true := by
  decide +kernel
def t171923 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171923_ok : checkTreeNode 12 85 13 [1,4,0,3,10,11,8,6,0,7,2] [12] [] t171923 = true := by
  decide +kernel
def t171922 : CertTree := (.conflictDup 4 6 8 10)
theorem t171922_ok : checkTreeNode 12 85 13 [1,4,0,3,11,8,10,6,12,7,2] [] [] t171922 = true := by
  decide +kernel
def t171921 : CertTree := (.conflictDup 1 3 6 8)
theorem t171921_ok : checkTreeNode 12 85 13 [1,4,12,3,11,8,10,6,0,7,2] [] [] t171921 = true := by
  decide +kernel
def t171920 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171920_ok : checkTreeNode 12 85 13 [1,4,0,3,11,8,10,6,0,7,2] [12] [] t171920 = true := by
  decide +kernel
def t171919 : CertTree := (.conflictDup 3 6 8 11)
theorem t171919_ok : checkTreeNode 12 85 13 [1,4,0,3,10,8,11,6,12,7,2] [] [] t171919 = true := by
  decide +kernel
def t171918 : CertTree := (.conflictDup 0 3 6 8)
theorem t171918_ok : checkTreeNode 12 85 13 [1,4,12,3,10,8,11,6,0,7,2] [] [] t171918 = true := by
  decide +kernel
def t171917 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171917_ok : checkTreeNode 12 85 13 [1,4,0,3,10,8,11,6,0,7,2] [12] [] t171917 = true := by
  decide +kernel
def t171916 : CertTree := (.branch false t193867 [(2,t193868),(5,t193869)])
theorem t171916_ok : checkTreeNode 12 85 13 [1,4,0,3,8,0,12,6,10,7,2] [] [] t171916 = true := by
  dsimp only [t171916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193867_ok,t193868_ok,t193869_ok]
  decide +kernel
def t171915 : CertTree := (.conflictDup 3 6 7 10)
theorem t171915_ok : checkTreeNode 12 85 13 [1,4,0,3,8,12,0,6,10,7,2] [] [] t171915 = true := by
  decide +kernel
def t171914 : CertTree := (.conflictDup 1 4 8 11)
theorem t171914_ok : checkTreeNode 12 85 13 [1,4,12,3,8,0,0,6,10,7,2] [] [] t171914 = true := by
  decide +kernel
def t171913 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t171913_ok : checkTreeNode 12 85 13 [1,4,0,3,8,0,0,6,10,7,2] [12] [] t171913 = true := by
  decide +kernel
def t171912 : CertTree := (.branch false t193864 [(2,t193865),(5,t193866)])
theorem t171912_ok : checkTreeNode 12 85 13 [1,4,0,3,8,0,10,6,12,7,2] [] [] t171912 = true := by
  dsimp only [t171912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193864_ok,t193865_ok,t193866_ok]
  decide +kernel
def t171911 : CertTree := (.branch false t193861 [(2,t193862),(8,t193863)])
theorem t171911_ok : checkTreeNode 12 85 13 [1,4,0,3,8,12,10,6,0,7,2] [] [] t171911 = true := by
  dsimp only [t171911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193861_ok,t193862_ok,t193863_ok]
  decide +kernel
def t171910 : CertTree := (.conflictDup 1 3 6 8)
theorem t171910_ok : checkTreeNode 12 85 13 [1,4,12,3,8,0,10,6,0,7,2] [] [] t171910 = true := by
  decide +kernel
def t171909 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t171909_ok : checkTreeNode 12 85 13 [1,4,0,3,8,0,10,6,0,7,2] [12] [] t171909 = true := by
  decide +kernel
def t171908 : CertTree := (.conflictDup 3 6 8 11)
theorem t171908_ok : checkTreeNode 12 85 13 [1,4,0,3,8,10,0,6,12,7,2] [] [] t171908 = true := by
  decide +kernel
def t171907 : CertTree := (.conflictDup 4 6 6 8)
theorem t171907_ok : checkTreeNode 12 85 13 [1,4,0,3,8,10,12,6,0,7,2] [] [] t171907 = true := by
  decide +kernel
def t171906 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t171906_ok : checkTreeNode 12 85 13 [1,4,12,3,8,10,0,6,0,7,2] [] [] t171906 = true := by
  decide +kernel
def t171905 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171905_ok : checkTreeNode 12 85 13 [1,4,0,3,8,10,0,6,0,7,2] [12] [] t171905 = true := by
  decide +kernel
def t171904 : CertTree := (.conflictDup 5 7 8 11)
theorem t171904_ok : checkTreeNode 12 85 13 [1,4,0,3,11,12,7,6,9,8,2] [] [] t171904 = true := by
  decide +kernel
def t171903 : CertTree := (.conflictDup 1 4 8 11)
theorem t171903_ok : checkTreeNode 12 85 13 [1,4,12,3,11,0,7,6,9,8,2] [] [] t171903 = true := by
  decide +kernel
def t171902 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171902_ok : checkTreeNode 12 85 13 [1,4,0,3,11,0,7,6,9,8,2] [12] [] t171902 = true := by
  decide +kernel
def t171901 : CertTree := (.conflictDup 4 6 8 11)
theorem t171901_ok : checkTreeNode 12 85 13 [1,4,0,3,12,9,7,6,11,8,2] [] [] t171901 = true := by
  decide +kernel
def t171900 : CertTree := (.conflictDup 1 4 8 10)
theorem t171900_ok : checkTreeNode 12 85 13 [1,4,12,3,0,9,7,6,11,8,2] [] [] t171900 = true := by
  decide +kernel
def t171899 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171899_ok : checkTreeNode 12 85 13 [1,4,0,3,0,9,7,6,11,8,2] [12] [] t171899 = true := by
  decide +kernel
def t171898 : CertTree := (.conflictDup 5 8 8 11)
theorem t171898_ok : checkTreeNode 12 85 13 [1,4,0,3,11,9,7,6,12,8,2] [] [] t171898 = true := by
  decide +kernel
def t171897 : CertTree := (.conflictDup 1 3 5 7)
theorem t171897_ok : checkTreeNode 12 85 13 [1,4,12,3,11,9,7,6,0,8,2] [] [] t171897 = true := by
  decide +kernel
def t171896 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171896_ok : checkTreeNode 12 85 13 [1,4,0,3,11,9,7,6,0,8,2] [12] [] t171896 = true := by
  decide +kernel
def t171895 : CertTree := (.advance 6 8 t193860)
theorem t171895_ok : checkTreeNode 12 85 13 [1,4,0,3,9,0,7,6,11,8,2] [] [] t171895 = true := by
  dsimp only [t171895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193860_ok]
  decide +kernel
def t171894 : CertTree := (.advance 6 8 t193859)
theorem t171894_ok : checkTreeNode 12 85 13 [1,4,0,3,9,11,7,6,0,8,2] [] [] t171894 = true := by
  dsimp only [t171894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193859_ok]
  decide +kernel
def t137340 : CertTree := (.branch false t172018 [(2,t172019),(5,t172020),(6,t172021)])
theorem t137340_ok : checkTreeNode 12 85 12 [1,4,0,3,7,0,0,11,9,6,2] [] [] t137340 = true := by
  dsimp only [t137340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172018_ok,t172019_ok,t172020_ok,t172021_ok]
  decide +kernel
def t137339 : CertTree := (.branch false t172014 [(2,t172015),(5,t172016),(7,t172017)])
theorem t137339_ok : checkTreeNode 12 85 12 [1,4,0,3,7,0,11,0,9,6,2] [] [] t137339 = true := by
  dsimp only [t137339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172014_ok,t172015_ok,t172016_ok,t172017_ok]
  decide +kernel
def t137338 : CertTree := (.branch false t172010 [(2,t172011),(6,t172012),(7,t172013)])
theorem t137338_ok : checkTreeNode 12 85 12 [1,4,0,3,7,11,0,0,9,6,2] [] [] t137338 = true := by
  dsimp only [t137338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172010_ok,t172011_ok,t172012_ok,t172013_ok]
  decide +kernel
def t137337 : CertTree := (.conflictDup 1 3 8 10)
theorem t137337_ok : checkTreeNode 12 85 12 [1,4,11,3,7,0,0,0,9,6,2] [] [] t137337 = true := by
  decide +kernel
def t137336 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t137336_ok : checkTreeNode 12 85 12 [1,4,0,3,7,0,0,0,9,6,2] [11] [] t137336 = true := by
  decide +kernel
def t137335 : CertTree := (.branch false t172006 [(2,t172007),(5,t172008),(6,t172009)])
theorem t137335_ok : checkTreeNode 12 85 12 [1,4,0,3,7,0,0,9,11,6,2] [] [] t137335 = true := by
  dsimp only [t137335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172006_ok,t172007_ok,t172008_ok,t172009_ok]
  decide +kernel
def t137334 : CertTree := (.branch false t172002 [(2,t172003),(5,t172004),(8,t172005)])
theorem t137334_ok : checkTreeNode 12 85 12 [1,4,0,3,7,0,11,9,0,6,2] [] [] t137334 = true := by
  dsimp only [t137334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172002_ok,t172003_ok,t172004_ok,t172005_ok]
  decide +kernel
def t137333 : CertTree := (.branch false t171998 [(2,t171999),(6,t172000),(8,t172001)])
theorem t137333_ok : checkTreeNode 12 85 12 [1,4,0,3,7,11,0,9,0,6,2] [] [] t137333 = true := by
  dsimp only [t137333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171998_ok,t171999_ok,t172000_ok,t172001_ok]
  decide +kernel
def t137332 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t137332_ok : checkTreeNode 12 85 12 [1,4,11,3,7,0,0,9,0,6,2] [] [] t137332 = true := by
  decide +kernel
def t137331 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t137331_ok : checkTreeNode 12 85 12 [1,4,0,3,7,0,0,9,0,6,2] [11] [] t137331 = true := by
  decide +kernel
def t137330 : CertTree := (.branch false t171994 [(2,t171995),(5,t171996),(7,t171997)])
theorem t137330_ok : checkTreeNode 12 85 12 [1,4,0,3,7,0,9,0,11,6,2] [] [] t137330 = true := by
  dsimp only [t137330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171994_ok,t171995_ok,t171996_ok,t171997_ok]
  decide +kernel
def t137329 : CertTree := (.branch false t171990 [(2,t171991),(5,t171992),(8,t171993)])
theorem t137329_ok : checkTreeNode 12 85 12 [1,4,0,3,7,0,9,11,0,6,2] [] [] t137329 = true := by
  dsimp only [t137329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171990_ok,t171991_ok,t171992_ok,t171993_ok]
  decide +kernel
def t137328 : CertTree := (.branch false t171986 [(2,t171987),(7,t171988),(8,t171989)])
theorem t137328_ok : checkTreeNode 12 85 12 [1,4,0,3,7,11,9,0,0,6,2] [] [] t137328 = true := by
  dsimp only [t137328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171986_ok,t171987_ok,t171988_ok,t171989_ok]
  decide +kernel
def t137327 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t137327_ok : checkTreeNode 12 85 12 [1,4,11,3,7,0,9,0,0,6,2] [] [] t137327 = true := by
  decide +kernel
def t137326 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t137326_ok : checkTreeNode 12 85 12 [1,4,0,3,7,0,9,0,0,6,2] [11] [] t137326 = true := by
  decide +kernel
def t137325 : CertTree := (.conflictDup 3 6 8 11)
theorem t137325_ok : checkTreeNode 12 85 12 [1,4,0,3,7,9,0,0,11,6,2] [] [] t137325 = true := by
  decide +kernel
def t137324 : CertTree := (.branch false t171982 [(2,t171983),(6,t171984),(8,t171985)])
theorem t137324_ok : checkTreeNode 12 85 12 [1,4,0,3,7,9,0,11,0,6,2] [] [] t137324 = true := by
  dsimp only [t137324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171982_ok,t171983_ok,t171984_ok,t171985_ok]
  decide +kernel
def t137323 : CertTree := (.branch false t171978 [(2,t171979),(7,t171980),(8,t171981)])
theorem t137323_ok : checkTreeNode 12 85 12 [1,4,0,3,7,9,11,0,0,6,2] [] [] t137323 = true := by
  dsimp only [t137323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171978_ok,t171979_ok,t171980_ok,t171981_ok]
  decide +kernel
def t137322 : CertTree := (.conflictDup 0 3 4 6)
theorem t137322_ok : checkTreeNode 12 85 12 [1,4,11,3,7,9,0,0,0,6,2] [] [] t137322 = true := by
  decide +kernel
def t137321 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t137321_ok : checkTreeNode 12 85 12 [1,4,0,3,7,9,0,0,0,6,2] [11] [] t137321 = true := by
  decide +kernel
def t137267 : CertTree := (.conflictDup 5 7 7 10)
theorem t137267_ok : checkTreeNode 12 85 12 [1,4,0,3,0,11,10,6,8,7,2] [] [] t137267 = true := by
  decide +kernel
def t137266 : CertTree := (.conflictDup 3 5 7 9)
theorem t137266_ok : checkTreeNode 12 85 12 [1,4,0,3,11,0,10,6,8,7,2] [] [] t137266 = true := by
  decide +kernel
def t137265 : CertTree := (.conflictDup 1 3 8 10)
theorem t137265_ok : checkTreeNode 12 85 12 [1,4,11,3,0,0,10,6,8,7,2] [] [] t137265 = true := by
  decide +kernel
def t137264 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137264_ok : checkTreeNode 12 85 12 [1,4,0,3,0,0,10,6,8,7,2] [11] [] t137264 = true := by
  decide +kernel
def t137263 : CertTree := (.conflictDup 6 8 8 11)
theorem t137263_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,11,6,8,7,2] [] [] t137263 = true := by
  decide +kernel
def t137262 : CertTree := (.conflictDup 4 6 7 10)
theorem t137262_ok : checkTreeNode 12 85 12 [1,4,0,3,11,10,0,6,8,7,2] [] [] t137262 = true := by
  decide +kernel
def t137261 : CertTree := (.conflictDup 1 3 8 10)
theorem t137261_ok : checkTreeNode 12 85 12 [1,4,11,3,0,10,0,6,8,7,2] [] [] t137261 = true := by
  decide +kernel
def t137260 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137260_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,0,6,8,7,2] [11] [] t137260 = true := by
  decide +kernel
def t137259 : CertTree := (.conflictDup 6 8 8 11)
theorem t137259_ok : checkTreeNode 12 85 12 [1,4,0,3,10,0,11,6,8,7,2] [] [] t137259 = true := by
  decide +kernel
def t137258 : CertTree := (.conflictDup 4 6 7 10)
theorem t137258_ok : checkTreeNode 12 85 12 [1,4,0,3,10,11,0,6,8,7,2] [] [] t137258 = true := by
  decide +kernel
def t137257 : CertTree := (.conflictDup 1 3 8 10)
theorem t137257_ok : checkTreeNode 12 85 12 [1,4,11,3,10,0,0,6,8,7,2] [] [] t137257 = true := by
  decide +kernel
def t137256 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t137256_ok : checkTreeNode 12 85 12 [1,4,0,3,10,0,0,6,8,7,2] [11] [] t137256 = true := by
  decide +kernel
def t137255 : CertTree := (.conflictDup 5 7 8 11)
theorem t137255_ok : checkTreeNode 12 85 12 [1,4,0,3,0,11,8,6,10,7,2] [] [] t137255 = true := by
  decide +kernel
def t137254 : CertTree := (.conflictDup 3 5 6 8)
theorem t137254_ok : checkTreeNode 12 85 12 [1,4,0,3,11,0,8,6,10,7,2] [] [] t137254 = true := by
  decide +kernel
def t137253 : CertTree := (.conflictDup 0 4 8 11)
theorem t137253_ok : checkTreeNode 12 85 12 [1,4,11,3,0,0,8,6,10,7,2] [] [] t137253 = true := by
  decide +kernel
def t137252 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137252_ok : checkTreeNode 12 85 12 [1,4,0,3,0,0,8,6,10,7,2] [11] [] t137252 = true := by
  decide +kernel
def t137251 : CertTree := (.conflictDup 5 7 8 10)
theorem t137251_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,8,6,11,7,2] [] [] t137251 = true := by
  decide +kernel
def t137250 : CertTree := (.conflictDup 3 5 6 8)
theorem t137250_ok : checkTreeNode 12 85 12 [1,4,0,3,11,10,8,6,0,7,2] [] [] t137250 = true := by
  decide +kernel
def t137249 : CertTree := (.conflictDup 2 4 6 8)
theorem t137249_ok : checkTreeNode 12 85 12 [1,4,11,3,0,10,8,6,0,7,2] [] [] t137249 = true := by
  decide +kernel
def t137248 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137248_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,8,6,0,7,2] [11] [] t137248 = true := by
  decide +kernel
def t137247 : CertTree := (.branch false t171926 [(2,t171927),(5,t171928)])
theorem t137247_ok : checkTreeNode 12 85 12 [1,4,0,3,10,0,8,6,11,7,2] [] [] t137247 = true := by
  dsimp only [t137247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171926_ok,t171927_ok,t171928_ok]
  decide +kernel
def t137246 : CertTree := (.branch false t171923 [(2,t171924),(8,t171925)])
theorem t137246_ok : checkTreeNode 12 85 12 [1,4,0,3,10,11,8,6,0,7,2] [] [] t137246 = true := by
  dsimp only [t137246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171923_ok,t171924_ok,t171925_ok]
  decide +kernel
def t137245 : CertTree := (.conflictDup 2 4 6 8)
theorem t137245_ok : checkTreeNode 12 85 12 [1,4,11,3,10,0,8,6,0,7,2] [] [] t137245 = true := by
  decide +kernel
def t137244 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t137244_ok : checkTreeNode 12 85 12 [1,4,0,3,10,0,8,6,0,7,2] [11] [] t137244 = true := by
  decide +kernel
def t137243 : CertTree := (.conflictDup 5 7 8 11)
theorem t137243_ok : checkTreeNode 12 85 12 [1,4,0,3,0,8,11,6,10,7,2] [] [] t137243 = true := by
  decide +kernel
def t137242 : CertTree := (.conflictDup 4 6 8 11)
theorem t137242_ok : checkTreeNode 12 85 12 [1,4,0,3,11,8,0,6,10,7,2] [] [] t137242 = true := by
  decide +kernel
def t137241 : CertTree := (.conflictDup 0 4 8 11)
theorem t137241_ok : checkTreeNode 12 85 12 [1,4,11,3,0,8,0,6,10,7,2] [] [] t137241 = true := by
  decide +kernel
def t137240 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137240_ok : checkTreeNode 12 85 12 [1,4,0,3,0,8,0,6,10,7,2] [11] [] t137240 = true := by
  decide +kernel
def t137239 : CertTree := (.conflictDup 5 7 8 10)
theorem t137239_ok : checkTreeNode 12 85 12 [1,4,0,3,0,8,10,6,11,7,2] [] [] t137239 = true := by
  decide +kernel
def t137238 : CertTree := (.branch false t171920 [(2,t171921),(8,t171922)])
theorem t137238_ok : checkTreeNode 12 85 12 [1,4,0,3,11,8,10,6,0,7,2] [] [] t137238 = true := by
  dsimp only [t137238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171920_ok,t171921_ok,t171922_ok]
  decide +kernel
def t137237 : CertTree := (.conflictDup 0 3 6 8)
theorem t137237_ok : checkTreeNode 12 85 12 [1,4,11,3,0,8,10,6,0,7,2] [] [] t137237 = true := by
  decide +kernel
def t137236 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137236_ok : checkTreeNode 12 85 12 [1,4,0,3,0,8,10,6,0,7,2] [11] [] t137236 = true := by
  decide +kernel
def t137235 : CertTree := (.conflictDup 4 6 8 10)
theorem t137235_ok : checkTreeNode 12 85 12 [1,4,0,3,10,8,0,6,11,7,2] [] [] t137235 = true := by
  decide +kernel
def t137234 : CertTree := (.branch false t171917 [(2,t171918),(8,t171919)])
theorem t137234_ok : checkTreeNode 12 85 12 [1,4,0,3,10,8,11,6,0,7,2] [] [] t137234 = true := by
  dsimp only [t137234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171917_ok,t171918_ok,t171919_ok]
  decide +kernel
def t137233 : CertTree := (.conflictDup 1 4 4 6)
theorem t137233_ok : checkTreeNode 12 85 12 [1,4,11,3,10,8,0,6,0,7,2] [] [] t137233 = true := by
  decide +kernel
def t137232 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137232_ok : checkTreeNode 12 85 12 [1,4,0,3,10,8,0,6,0,7,2] [11] [] t137232 = true := by
  decide +kernel
def t137231 : CertTree := (.branch false t171913 [(2,t171914),(5,t171915),(6,t171916)])
theorem t137231_ok : checkTreeNode 12 85 12 [1,4,0,3,8,0,0,6,10,7,2] [] [] t137231 = true := by
  dsimp only [t137231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171913_ok,t171914_ok,t171915_ok,t171916_ok]
  decide +kernel
def t137230 : CertTree := (.branch false t171909 [(2,t171910),(5,t171911),(8,t171912)])
theorem t137230_ok : checkTreeNode 12 85 12 [1,4,0,3,8,0,10,6,0,7,2] [] [] t137230 = true := by
  dsimp only [t137230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171909_ok,t171910_ok,t171911_ok,t171912_ok]
  decide +kernel
def t137229 : CertTree := (.branch false t171905 [(2,t171906),(6,t171907),(8,t171908)])
theorem t137229_ok : checkTreeNode 12 85 12 [1,4,0,3,8,10,0,6,0,7,2] [] [] t137229 = true := by
  dsimp only [t137229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171905_ok,t171906_ok,t171907_ok,t171908_ok]
  decide +kernel
def t137228 : CertTree := (.conflictDup 6 8 8 11)
theorem t137228_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,11,6,7,8,2] [] [] t137228 = true := by
  decide +kernel
def t137227 : CertTree := (.conflictDup 3 6 7 11)
theorem t137227_ok : checkTreeNode 12 85 12 [1,4,0,3,11,9,0,6,7,8,2] [] [] t137227 = true := by
  decide +kernel
def t137226 : CertTree := (.conflictDup 1 3 8 10)
theorem t137226_ok : checkTreeNode 12 85 12 [1,4,11,3,0,9,0,6,7,8,2] [] [] t137226 = true := by
  decide +kernel
def t137225 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137225_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,0,6,7,8,2] [11] [] t137225 = true := by
  decide +kernel
def t137224 : CertTree := (.conflictDup 6 8 8 11)
theorem t137224_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,11,6,7,8,2] [] [] t137224 = true := by
  decide +kernel
def t137223 : CertTree := (.conflictDup 3 6 7 11)
theorem t137223_ok : checkTreeNode 12 85 12 [1,4,0,3,9,11,0,6,7,8,2] [] [] t137223 = true := by
  decide +kernel
def t137222 : CertTree := (.conflictDup 1 3 8 10)
theorem t137222_ok : checkTreeNode 12 85 12 [1,4,11,3,9,0,0,6,7,8,2] [] [] t137222 = true := by
  decide +kernel
def t137221 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t137221_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,0,6,7,8,2] [11] [] t137221 = true := by
  decide +kernel
def t137220 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137220_ok : checkTreeNode 12 85 12 [1,4,0,3,0,11,7,6,9,8,2] [] [] t137220 = true := by
  decide +kernel
def t137219 : CertTree := (.branch false t171902 [(2,t171903),(5,t171904)])
theorem t137219_ok : checkTreeNode 12 85 12 [1,4,0,3,11,0,7,6,9,8,2] [] [] t137219 = true := by
  dsimp only [t137219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171902_ok,t171903_ok,t171904_ok]
  decide +kernel
def t137218 : CertTree := (.conflictDup 0 4 8 11)
theorem t137218_ok : checkTreeNode 12 85 12 [1,4,11,3,0,0,7,6,9,8,2] [] [] t137218 = true := by
  decide +kernel
def t137217 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137217_ok : checkTreeNode 12 85 12 [1,4,0,3,0,0,7,6,9,8,2] [11] [] t137217 = true := by
  decide +kernel
def t137216 : CertTree := (.branch false t171899 [(2,t171900),(4,t171901)])
theorem t137216_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,7,6,11,8,2] [] [] t137216 = true := by
  dsimp only [t137216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171899_ok,t171900_ok,t171901_ok]
  decide +kernel
def t137215 : CertTree := (.branch false t171896 [(2,t171897),(8,t171898)])
theorem t137215_ok : checkTreeNode 12 85 12 [1,4,0,3,11,9,7,6,0,8,2] [] [] t137215 = true := by
  dsimp only [t137215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171896_ok,t171897_ok,t171898_ok]
  decide +kernel
def t137214 : CertTree := (.conflictDup 0 3 5 7)
theorem t137214_ok : checkTreeNode 12 85 12 [1,4,11,3,0,9,7,6,0,8,2] [] [] t137214 = true := by
  decide +kernel
def t137213 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137213_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,7,6,0,8,2] [11] [] t137213 = true := by
  decide +kernel
def t137212 : CertTree := (.advance 3 5 t171895)
theorem t137212_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,7,6,11,8,2] [] [] t137212 = true := by
  dsimp only [t137212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171895_ok]
  decide +kernel
def t137211 : CertTree := (.advance 3 5 t171894)
theorem t137211_ok : checkTreeNode 12 85 12 [1,4,0,3,9,11,7,6,0,8,2] [] [] t137211 = true := by
  dsimp only [t137211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171894_ok]
  decide +kernel
def t137210 : CertTree := (.dual 6 [(1,p 0x2e5a504473143188)] [])
theorem t137210_ok : checkTreeNode 12 85 12 [1,4,11,3,9,0,7,6,0,8,2] [] [] t137210 = true := by
  decide +kernel
def t137209 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t137209_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,7,6,0,8,2] [11] [] t137209 = true := by
  decide +kernel
def t98873 : CertTree := (.branch false t137336 [(2,t137337),(5,t137338),(6,t137339),(7,t137340)])
theorem t98873_ok : checkTreeNode 12 85 11 [1,4,0,3,7,0,0,0,9,6,2] [] [] t98873 = true := by
  dsimp only [t98873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137336_ok,t137337_ok,t137338_ok,t137339_ok,t137340_ok]
  decide +kernel
def t98872 : CertTree := (.branch false t137331 [(2,t137332),(5,t137333),(6,t137334),(8,t137335)])
theorem t98872_ok : checkTreeNode 12 85 11 [1,4,0,3,7,0,0,9,0,6,2] [] [] t98872 = true := by
  dsimp only [t98872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137331_ok,t137332_ok,t137333_ok,t137334_ok,t137335_ok]
  decide +kernel
def t98871 : CertTree := (.branch false t137326 [(2,t137327),(5,t137328),(7,t137329),(8,t137330)])
theorem t98871_ok : checkTreeNode 12 85 11 [1,4,0,3,7,0,9,0,0,6,2] [] [] t98871 = true := by
  dsimp only [t98871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137326_ok,t137327_ok,t137328_ok,t137329_ok,t137330_ok]
  decide +kernel
def t98870 : CertTree := (.branch false t137321 [(2,t137322),(6,t137323),(7,t137324),(8,t137325)])
theorem t98870_ok : checkTreeNode 12 85 11 [1,4,0,3,7,9,0,0,0,6,2] [] [] t98870 = true := by
  dsimp only [t98870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137321_ok,t137322_ok,t137323_ok,t137324_ok,t137325_ok]
  decide +kernel
def t98797 : CertTree := (.branch false t137264 [(2,t137265),(4,t137266),(5,t137267)])
theorem t98797_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,10,6,8,7,2] [] [] t98797 = true := by
  dsimp only [t98797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137264_ok,t137265_ok,t137266_ok,t137267_ok]
  decide +kernel
def t98796 : CertTree := (.branch false t137260 [(2,t137261),(4,t137262),(6,t137263)])
theorem t98796_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,0,6,8,7,2] [] [] t98796 = true := by
  dsimp only [t98796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137260_ok,t137261_ok,t137262_ok,t137263_ok]
  decide +kernel
def t98795 : CertTree := (.branch false t137256 [(2,t137257),(5,t137258),(6,t137259)])
theorem t98795_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,0,6,8,7,2] [] [] t98795 = true := by
  dsimp only [t98795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137256_ok,t137257_ok,t137258_ok,t137259_ok]
  decide +kernel
def t98794 : CertTree := (.conflictDup 1 4 8 11)
theorem t98794_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,0,6,8,7,2] [] [] t98794 = true := by
  decide +kernel
def t98793 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t98793_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,0,6,8,7,2] [10] [] t98793 = true := by
  decide +kernel
def t98792 : CertTree := (.branch false t137252 [(2,t137253),(4,t137254),(5,t137255)])
theorem t98792_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,8,6,10,7,2] [] [] t98792 = true := by
  dsimp only [t98792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137252_ok,t137253_ok,t137254_ok,t137255_ok]
  decide +kernel
def t98791 : CertTree := (.branch false t137248 [(2,t137249),(4,t137250),(8,t137251)])
theorem t98791_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,8,6,0,7,2] [] [] t98791 = true := by
  dsimp only [t98791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137248_ok,t137249_ok,t137250_ok,t137251_ok]
  decide +kernel
def t98790 : CertTree := (.branch false t137244 [(2,t137245),(5,t137246),(8,t137247)])
theorem t98790_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,8,6,0,7,2] [] [] t98790 = true := by
  dsimp only [t98790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137244_ok,t137245_ok,t137246_ok,t137247_ok]
  decide +kernel
def t98789 : CertTree := (.conflictDup 1 3 6 8)
theorem t98789_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,8,6,0,7,2] [] [] t98789 = true := by
  decide +kernel
def t98788 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t98788_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,8,6,0,7,2] [10] [] t98788 = true := by
  decide +kernel
def t98787 : CertTree := (.branch false t137240 [(2,t137241),(4,t137242),(6,t137243)])
theorem t98787_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,0,6,10,7,2] [] [] t98787 = true := by
  dsimp only [t98787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137240_ok,t137241_ok,t137242_ok,t137243_ok]
  decide +kernel
def t98786 : CertTree := (.branch false t137236 [(2,t137237),(4,t137238),(8,t137239)])
theorem t98786_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,10,6,0,7,2] [] [] t98786 = true := by
  dsimp only [t98786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137236_ok,t137237_ok,t137238_ok,t137239_ok]
  decide +kernel
def t98785 : CertTree := (.branch false t137232 [(2,t137233),(6,t137234),(8,t137235)])
theorem t98785_ok : checkTreeNode 12 85 11 [1,4,0,3,10,8,0,6,0,7,2] [] [] t98785 = true := by
  dsimp only [t98785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137232_ok,t137233_ok,t137234_ok,t137235_ok]
  decide +kernel
def t98784 : CertTree := (.dual 8 [(1,p 0x1725282241cc3462902946),(1,p 0xb9294111ce61a2948)] [])
theorem t98784_ok : checkTreeNode 12 85 11 [1,4,10,3,0,8,0,6,0,7,2] [] [] t98784 = true := by
  decide +kernel
def t98783 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98783_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,0,6,0,7,2] [10] [] t98783 = true := by
  decide +kernel
def t98782 : CertTree := (.advance 3 5 t137231)
theorem t98782_ok : checkTreeNode 12 85 11 [1,4,0,3,8,0,0,6,10,7,2] [] [] t98782 = true := by
  dsimp only [t98782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137231_ok]
  decide +kernel
def t98781 : CertTree := (.advance 3 5 t137230)
theorem t98781_ok : checkTreeNode 12 85 11 [1,4,0,3,8,0,10,6,0,7,2] [] [] t98781 = true := by
  dsimp only [t98781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137230_ok]
  decide +kernel
def t98780 : CertTree := (.advance 3 5 t137229)
theorem t98780_ok : checkTreeNode 12 85 11 [1,4,0,3,8,10,0,6,0,7,2] [] [] t98780 = true := by
  dsimp only [t98780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137229_ok]
  decide +kernel
def t98779 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t98779_ok : checkTreeNode 12 85 11 [1,4,10,3,8,0,0,6,0,7,2] [] [] t98779 = true := by
  decide +kernel
def t98778 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t98778_ok : checkTreeNode 12 85 11 [1,4,0,3,8,0,0,6,0,7,2] [10] [] t98778 = true := by
  decide +kernel
def t98777 : CertTree := (.branch false t137225 [(2,t137226),(4,t137227),(6,t137228)])
theorem t98777_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,0,6,7,8,2] [] [] t98777 = true := by
  dsimp only [t98777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137225_ok,t137226_ok,t137227_ok,t137228_ok]
  decide +kernel
def t98776 : CertTree := (.branch false t137221 [(2,t137222),(5,t137223),(6,t137224)])
theorem t98776_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,0,6,7,8,2] [] [] t98776 = true := by
  dsimp only [t98776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137221_ok,t137222_ok,t137223_ok,t137224_ok]
  decide +kernel
def t98775 : CertTree := (.conflictDup 5 7 8 11)
theorem t98775_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,8,6,7,9,2] [] [] t98775 = true := by
  decide +kernel
def t98774 : CertTree := (.conflictDup 3 5 7 9)
theorem t98774_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,8,6,7,9,2] [] [] t98774 = true := by
  decide +kernel
def t98773 : CertTree := (.conflictDup 0 4 8 11)
theorem t98773_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,8,6,7,9,2] [] [] t98773 = true := by
  decide +kernel
def t98772 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t98772_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,8,6,7,9,2] [10] [] t98772 = true := by
  decide +kernel
def t98771 : CertTree := (.conflictDup 5 7 8 11)
theorem t98771_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,10,6,7,9,2] [] [] t98771 = true := by
  decide +kernel
def t98770 : CertTree := (.conflictDup 4 6 8 11)
theorem t98770_ok : checkTreeNode 12 85 11 [1,4,0,3,10,8,0,6,7,9,2] [] [] t98770 = true := by
  decide +kernel
def t98769 : CertTree := (.conflictDup 0 4 8 11)
theorem t98769_ok : checkTreeNode 12 85 11 [1,4,10,3,0,8,0,6,7,9,2] [] [] t98769 = true := by
  decide +kernel
def t98768 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98768_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,0,6,7,9,2] [10] [] t98768 = true := by
  decide +kernel
def t98767 : CertTree := (.conflictDup 3 5 9 11)
theorem t98767_ok : checkTreeNode 12 85 11 [1,4,0,3,9,8,0,6,7,10,2] [] [] t98767 = true := by
  decide +kernel
def t98766 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c5a8c34518828c2)] [])
theorem t98766_ok : checkTreeNode 12 85 11 [1,4,0,3,9,8,10,6,7,0,2] [] [] t98766 = true := by
  decide +kernel
def t98765 : CertTree := (.conflictDup 2 4 7 9)
theorem t98765_ok : checkTreeNode 12 85 11 [1,4,10,3,9,8,0,6,7,0,2] [] [] t98765 = true := by
  decide +kernel
def t98764 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t98764_ok : checkTreeNode 12 85 11 [1,4,0,3,9,8,0,6,7,0,2] [10] [] t98764 = true := by
  decide +kernel
def t98763 : CertTree := (.conflictDup 4 6 8 10)
theorem t98763_ok : checkTreeNode 12 85 11 [1,4,0,3,8,9,0,6,7,10,2] [] [] t98763 = true := by
  decide +kernel
def t98762 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c5a8c34518828c2)] [])
theorem t98762_ok : checkTreeNode 12 85 11 [1,4,0,3,8,9,10,6,7,0,2] [] [] t98762 = true := by
  decide +kernel
def t98761 : CertTree := (.conflictDup 2 4 7 9)
theorem t98761_ok : checkTreeNode 12 85 11 [1,4,10,3,8,9,0,6,7,0,2] [] [] t98761 = true := by
  decide +kernel
def t98760 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t98760_ok : checkTreeNode 12 85 11 [1,4,0,3,8,9,0,6,7,0,2] [10] [] t98760 = true := by
  decide +kernel
def t98759 : CertTree := (.branch false t137217 [(2,t137218),(4,t137219),(5,t137220)])
theorem t98759_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,7,6,9,8,2] [] [] t98759 = true := by
  dsimp only [t98759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137217_ok,t137218_ok,t137219_ok,t137220_ok]
  decide +kernel
def t98758 : CertTree := (.branch false t137213 [(2,t137214),(4,t137215),(8,t137216)])
theorem t98758_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,7,6,0,8,2] [] [] t98758 = true := by
  dsimp only [t98758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137213_ok,t137214_ok,t137215_ok,t137216_ok]
  decide +kernel
def t98757 : CertTree := (.branch false t137209 [(2,t137210),(5,t137211),(8,t137212)])
theorem t98757_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,7,6,0,8,2] [] [] t98757 = true := by
  dsimp only [t98757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137209_ok,t137210_ok,t137211_ok,t137212_ok]
  decide +kernel
def t98756 : CertTree := (.conflictDup 5 7 8 10)
theorem t98756_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,7,6,8,9,2] [] [] t98756 = true := by
  decide +kernel
def t98755 : CertTree := (.conflictDup 3 5 6 8)
theorem t98755_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,7,6,8,9,2] [] [] t98755 = true := by
  decide +kernel
def t98754 : CertTree := (.conflictDup 1 4 8 10)
theorem t98754_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,7,6,8,9,2] [] [] t98754 = true := by
  decide +kernel
def t98753 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t98753_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,7,6,8,9,2] [10] [] t98753 = true := by
  decide +kernel
def t98752 : CertTree := (.conflictDup 5 8 8 11)
theorem t98752_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,7,6,10,9,2] [] [] t98752 = true := by
  decide +kernel
def t98751 : CertTree := (.conflictDup 3 5 6 8)
theorem t98751_ok : checkTreeNode 12 85 11 [1,4,0,3,10,8,7,6,0,9,2] [] [] t98751 = true := by
  decide +kernel
def t98750 : CertTree := (.conflictDup 2 4 6 8)
theorem t98750_ok : checkTreeNode 12 85 11 [1,4,10,3,0,8,7,6,0,9,2] [] [] t98750 = true := by
  decide +kernel
def t98749 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t98749_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,7,6,0,9,2] [10] [] t98749 = true := by
  decide +kernel
def t60971 : CertTree := (.advance 3 5 t98873)
theorem t60971_ok : checkTreeNode 12 85 10 [1,4,0,3,7,0,0,0,9,6,2] [] [] t60971 = true := by
  dsimp only [t60971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98873_ok]
  decide +kernel
def t60970 : CertTree := (.advance 3 5 t98872)
theorem t60970_ok : checkTreeNode 12 85 10 [1,4,0,3,7,0,0,9,0,6,2] [] [] t60970 = true := by
  dsimp only [t60970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98872_ok]
  decide +kernel
def t60969 : CertTree := (.advance 3 5 t98871)
theorem t60969_ok : checkTreeNode 12 85 10 [1,4,0,3,7,0,9,0,0,6,2] [] [] t60969 = true := by
  dsimp only [t60969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98871_ok]
  decide +kernel
def t60968 : CertTree := (.advance 3 5 t98870)
theorem t60968_ok : checkTreeNode 12 85 10 [1,4,0,3,7,9,0,0,0,6,2] [] [] t60968 = true := by
  dsimp only [t60968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98870_ok]
  decide +kernel
def t60967 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t60967_ok : checkTreeNode 12 85 10 [1,4,9,3,7,0,0,0,0,6,2] [] [] t60967 = true := by
  decide +kernel
def t60966 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t60966_ok : checkTreeNode 12 85 10 [1,4,0,3,7,0,0,0,0,6,2] [9] [] t60966 = true := by
  decide +kernel
def t60886 : CertTree := (.branch false t98793 [(2,t98794),(4,t98795),(5,t98796),(6,t98797)])
theorem t60886_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,0,6,8,7,2] [] [] t60886 = true := by
  dsimp only [t60886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98793_ok,t98794_ok,t98795_ok,t98796_ok,t98797_ok]
  decide +kernel
def t60885 : CertTree := (.branch false t98788 [(2,t98789),(4,t98790),(5,t98791),(8,t98792)])
theorem t60885_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,8,6,0,7,2] [] [] t60885 = true := by
  dsimp only [t60885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98788_ok,t98789_ok,t98790_ok,t98791_ok,t98792_ok]
  decide +kernel
def t60884 : CertTree := (.branch false t98783 [(2,t98784),(4,t98785),(6,t98786),(8,t98787)])
theorem t60884_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,0,6,0,7,2] [] [] t60884 = true := by
  dsimp only [t60884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98783_ok,t98784_ok,t98785_ok,t98786_ok,t98787_ok]
  decide +kernel
def t60883 : CertTree := (.branch false t98778 [(2,t98779),(5,t98780),(6,t98781),(8,t98782)])
theorem t60883_ok : checkTreeNode 12 85 10 [1,4,0,3,8,0,0,6,0,7,2] [] [] t60883 = true := by
  dsimp only [t60883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98778_ok,t98779_ok,t98780_ok,t98781_ok,t98782_ok]
  decide +kernel
def t60882 : CertTree := (.conflictDup 6 8 8 10)
theorem t60882_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,9,6,7,8,2] [] [] t60882 = true := by
  decide +kernel
def t60881 : CertTree := (.advance 9 11 t98777)
theorem t60881_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,0,6,7,8,2] [] [] t60881 = true := by
  dsimp only [t60881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98777_ok]
  decide +kernel
def t60880 : CertTree := (.advance 9 11 t98776)
theorem t60880_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,0,6,7,8,2] [] [] t60880 = true := by
  dsimp only [t60880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98776_ok]
  decide +kernel
def t60879 : CertTree := (.conflictDup 0 4 8 11)
theorem t60879_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,0,6,7,8,2] [] [] t60879 = true := by
  decide +kernel
def t60878 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t60878_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,0,6,7,8,2] [9] [] t60878 = true := by
  decide +kernel
def t60877 : CertTree := (.branch false t98772 [(2,t98773),(4,t98774),(5,t98775)])
theorem t60877_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,8,6,7,9,2] [] [] t60877 = true := by
  dsimp only [t60877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98772_ok,t98773_ok,t98774_ok,t98775_ok]
  decide +kernel
def t60876 : CertTree := (.dual 10002 [(294,p 0x5cb5245a902d472241482c518828c2),(294,p 0x5cb5245a902d472239482c418820c2),(883,p 0x2e5a922d481e314824418820c2)] [])
theorem t60876_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,8,6,7,0,2] [] [] t60876 = true := by
  decide +kernel
def t60875 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2),(1111,p 0x5294)] [])
theorem t60875_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,8,6,7,0,2] [] [] t60875 = true := by
  decide +kernel
def t60874 : CertTree := (.conflictDup 1 3 7 9)
theorem t60874_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,8,6,7,0,2] [] [] t60874 = true := by
  decide +kernel
def t60873 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t60873_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,8,6,7,0,2] [9] [] t60873 = true := by
  decide +kernel
def t60872 : CertTree := (.branch false t98768 [(2,t98769),(4,t98770),(6,t98771)])
theorem t60872_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,0,6,7,9,2] [] [] t60872 = true := by
  dsimp only [t60872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98768_ok,t98769_ok,t98770_ok,t98771_ok]
  decide +kernel
def t60871 : CertTree := (.dual 10002 [(294,p 0x5cb5245a902d472241482c518828c2),(294,p 0x5cb5245a902d472239482c418820c2),(883,p 0x2e5a922d481e314824418820c2)] [])
theorem t60871_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,9,6,7,0,2] [] [] t60871 = true := by
  decide +kernel
def t60870 : CertTree := (.branch false t98764 [(2,t98765),(6,t98766),(9,t98767)])
theorem t60870_ok : checkTreeNode 12 85 10 [1,4,0,3,9,8,0,6,7,0,2] [] [] t60870 = true := by
  dsimp only [t60870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98764_ok,t98765_ok,t98766_ok,t98767_ok]
  decide +kernel
def t60869 : CertTree := (.conflictDup 1 3 7 9)
theorem t60869_ok : checkTreeNode 12 85 10 [1,4,9,3,0,8,0,6,7,0,2] [] [] t60869 = true := by
  decide +kernel
def t60868 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t60868_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,0,6,7,0,2] [9] [] t60868 = true := by
  decide +kernel
def t60867 : CertTree := (.conflictDup 3 5 9 11)
theorem t60867_ok : checkTreeNode 12 85 10 [1,4,0,3,8,0,0,6,7,9,2] [] [] t60867 = true := by
  decide +kernel
def t60866 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2),(1111,p 0x5294)] [])
theorem t60866_ok : checkTreeNode 12 85 10 [1,4,0,3,8,0,9,6,7,0,2] [] [] t60866 = true := by
  decide +kernel
def t60865 : CertTree := (.branch false t98760 [(2,t98761),(6,t98762),(9,t98763)])
theorem t60865_ok : checkTreeNode 12 85 10 [1,4,0,3,8,9,0,6,7,0,2] [] [] t60865 = true := by
  dsimp only [t60865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98760_ok,t98761_ok,t98762_ok,t98763_ok]
  decide +kernel
def t60864 : CertTree := (.conflictDup 1 3 7 9)
theorem t60864_ok : checkTreeNode 12 85 10 [1,4,9,3,8,0,0,6,7,0,2] [] [] t60864 = true := by
  decide +kernel
def t60863 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t60863_ok : checkTreeNode 12 85 10 [1,4,0,3,8,0,0,6,7,0,2] [9] [] t60863 = true := by
  decide +kernel
def t60862 : CertTree := (.advance 9 11 t98759)
theorem t60862_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,7,6,9,8,2] [] [] t60862 = true := by
  dsimp only [t60862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98759_ok]
  decide +kernel
def t60861 : CertTree := (.advance 9 11 t98758)
theorem t60861_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,7,6,0,8,2] [] [] t60861 = true := by
  dsimp only [t60861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98758_ok]
  decide +kernel
def t60860 : CertTree := (.advance 9 11 t98757)
theorem t60860_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,7,6,0,8,2] [] [] t60860 = true := by
  dsimp only [t60860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98757_ok]
  decide +kernel
def t60859 : CertTree := (.conflictDup 1 3 6 8)
theorem t60859_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,7,6,0,8,2] [] [] t60859 = true := by
  decide +kernel
def t60858 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t60858_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,7,6,0,8,2] [9] [] t60858 = true := by
  decide +kernel
def t60857 : CertTree := (.branch false t98753 [(2,t98754),(4,t98755),(5,t98756)])
theorem t60857_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,7,6,8,9,2] [] [] t60857 = true := by
  dsimp only [t60857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98753_ok,t98754_ok,t98755_ok,t98756_ok]
  decide +kernel
def t60856 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t60856_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,7,6,8,0,2] [] [] t60856 = true := by
  decide +kernel
def t60855 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2),(1111,p 0x5294)] [])
theorem t60855_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,7,6,8,0,2] [] [] t60855 = true := by
  decide +kernel
def t60854 : CertTree := (.conflictDup 0 3 7 9)
theorem t60854_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,7,6,8,0,2] [] [] t60854 = true := by
  decide +kernel
def t60853 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t60853_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,7,6,8,0,2] [9] [] t60853 = true := by
  decide +kernel
def t60852 : CertTree := (.branch false t98749 [(2,t98750),(4,t98751),(8,t98752)])
theorem t60852_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,7,6,0,9,2] [] [] t60852 = true := by
  dsimp only [t60852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98749_ok,t98750_ok,t98751_ok,t98752_ok]
  decide +kernel
def t60851 : CertTree := (.conflictDup 5 7 7 9)
theorem t60851_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,7,6,9,0,2] [] [] t60851 = true := by
  decide +kernel
def t60850 : CertTree := (.dual 13 [(1,p 0x5d72d2816938b4984a4a3c618830c2)] [])
theorem t60850_ok : checkTreeNode 12 85 10 [1,4,0,3,9,8,7,6,0,0,2] [] [] t60850 = true := by
  decide +kernel
def t60849 : CertTree := (.conflictDup 1 3 6 8)
theorem t60849_ok : checkTreeNode 12 85 10 [1,4,9,3,0,8,7,6,0,0,2] [] [] t60849 = true := by
  decide +kernel
def t60848 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t60848_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,7,6,0,0,2] [9] [] t60848 = true := by
  decide +kernel
def t32350 : CertTree := (.branch false t60966 [(2,t60967),(5,t60968),(6,t60969),(7,t60970),(8,t60971)])
theorem t32350_ok : checkTreeNode 12 85 9 [1,4,0,3,7,0,0,0,0,6,2] [] [] t32350 = true := by
  dsimp only [t32350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60966_ok,t60967_ok,t60968_ok,t60969_ok,t60970_ok,t60971_ok]
  decide +kernel
def t32319 : CertTree := (.advance 9 11 t60886)
theorem t32319_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,0,6,8,7,2] [] [] t32319 = true := by
  dsimp only [t32319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60886_ok]
  decide +kernel
def t32318 : CertTree := (.advance 9 11 t60885)
theorem t32318_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,8,6,0,7,2] [] [] t32318 = true := by
  dsimp only [t32318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60885_ok]
  decide +kernel
def t32317 : CertTree := (.advance 9 11 t60884)
theorem t32317_ok : checkTreeNode 12 85 9 [1,4,0,3,0,8,0,6,0,7,2] [] [] t32317 = true := by
  dsimp only [t32317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60884_ok]
  decide +kernel
def t32316 : CertTree := (.advance 9 11 t60883)
theorem t32316_ok : checkTreeNode 12 85 9 [1,4,0,3,8,0,0,6,0,7,2] [] [] t32316 = true := by
  dsimp only [t32316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60883_ok]
  decide +kernel
def t32315 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x89a294a)] [])
theorem t32315_ok : checkTreeNode 12 85 9 [1,4,8,3,0,0,0,6,0,7,2] [] [] t32315 = true := by
  decide +kernel
def t32314 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t32314_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,0,6,0,7,2] [8] [] t32314 = true := by
  decide +kernel
def t32313 : CertTree := (.branch false t60878 [(2,t60879),(4,t60880),(5,t60881),(6,t60882)])
theorem t32313_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,0,6,7,8,2] [] [] t32313 = true := by
  dsimp only [t32313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60878_ok,t60879_ok,t60880_ok,t60881_ok,t60882_ok]
  decide +kernel
def t32312 : CertTree := (.branch false t60873 [(2,t60874),(4,t60875),(5,t60876),(9,t60877)])
theorem t32312_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,8,6,7,0,2] [] [] t32312 = true := by
  dsimp only [t32312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60873_ok,t60874_ok,t60875_ok,t60876_ok,t60877_ok]
  decide +kernel
def t32311 : CertTree := (.branch false t60868 [(2,t60869),(4,t60870),(6,t60871),(9,t60872)])
theorem t32311_ok : checkTreeNode 12 85 9 [1,4,0,3,0,8,0,6,7,0,2] [] [] t32311 = true := by
  dsimp only [t32311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60868_ok,t60869_ok,t60870_ok,t60871_ok,t60872_ok]
  decide +kernel
def t32310 : CertTree := (.branch false t60863 [(2,t60864),(5,t60865),(6,t60866),(9,t60867)])
theorem t32310_ok : checkTreeNode 12 85 9 [1,4,0,3,8,0,0,6,7,0,2] [] [] t32310 = true := by
  dsimp only [t32310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60863_ok,t60864_ok,t60865_ok,t60866_ok,t60867_ok]
  decide +kernel
def t32309 : CertTree := (.conflictDup 0 3 7 9)
theorem t32309_ok : checkTreeNode 12 85 9 [1,4,8,3,0,0,0,6,7,0,2] [] [] t32309 = true := by
  decide +kernel
def t32308 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t32308_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,0,6,7,0,2] [8] [] t32308 = true := by
  decide +kernel
def t32307 : CertTree := (.branch false t60858 [(2,t60859),(4,t60860),(5,t60861),(8,t60862)])
theorem t32307_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,7,6,0,8,2] [] [] t32307 = true := by
  dsimp only [t32307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60858_ok,t60859_ok,t60860_ok,t60861_ok,t60862_ok]
  decide +kernel
def t32306 : CertTree := (.branch false t60853 [(2,t60854),(4,t60855),(5,t60856),(9,t60857)])
theorem t32306_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,7,6,8,0,2] [] [] t32306 = true := by
  dsimp only [t32306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60853_ok,t60854_ok,t60855_ok,t60856_ok,t60857_ok]
  decide +kernel
def t32305 : CertTree := (.branch false t60848 [(2,t60849),(4,t60850),(8,t60851),(9,t60852)])
theorem t32305_ok : checkTreeNode 12 85 9 [1,4,0,3,0,8,7,6,0,0,2] [] [] t32305 = true := by
  dsimp only [t32305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60848_ok,t60849_ok,t60850_ok,t60851_ok,t60852_ok]
  decide +kernel
def t32304 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t32304_ok : checkTreeNode 12 85 9 [1,4,0,3,8,0,7,6,0,0,2] [] [] t32304 = true := by
  decide +kernel
def t32303 : CertTree := (.conflictDup 0 3 6 8)
theorem t32303_ok : checkTreeNode 12 85 9 [1,4,8,3,0,0,7,6,0,0,2] [] [] t32303 = true := by
  decide +kernel
def t32302 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t32302_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,7,6,0,0,2] [8] [] t32302 = true := by
  decide +kernel
def t16182 : CertTree := (.advance 9 11 t32350)
theorem t16182_ok : checkTreeNode 12 85 8 [1,4,0,3,7,0,0,0,0,6,2] [] [] t16182 = true := by
  dsimp only [t16182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32350_ok]
  decide +kernel
def t16181 : CertTree := (.dual 1 [(1,p 0x2689e318c)] [])
theorem t16181_ok : checkTreeNode 12 85 8 [1,4,7,3,0,0,0,0,0,6,2] [] [] t16181 = true := by
  decide +kernel
def t16180 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t16180_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,0,0,0,6,2] [7] [] t16180 = true := by
  decide +kernel
def t16172 : CertTree := (.branch false t32314 [(2,t32315),(4,t32316),(5,t32317),(6,t32318),(8,t32319)])
theorem t16172_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,0,6,0,7,2] [] [] t16172 = true := by
  dsimp only [t16172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32314_ok,t32315_ok,t32316_ok,t32317_ok,t32318_ok,t32319_ok]
  decide +kernel
def t16171 : CertTree := (.branch false t32308 [(2,t32309),(4,t32310),(5,t32311),(6,t32312),(9,t32313)])
theorem t16171_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,0,6,7,0,2] [] [] t16171 = true := by
  dsimp only [t16171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32308_ok,t32309_ok,t32310_ok,t32311_ok,t32312_ok,t32313_ok]
  decide +kernel
def t16170 : CertTree := (.branch false t32302 [(2,t32303),(4,t32304),(5,t32305),(8,t32306),(9,t32307)])
theorem t16170_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,7,6,0,0,2] [] [] t16170 = true := by
  dsimp only [t16170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32302_ok,t32303_ok,t32304_ok,t32305_ok,t32306_ok,t32307_ok]
  decide +kernel
end Pure12L85
