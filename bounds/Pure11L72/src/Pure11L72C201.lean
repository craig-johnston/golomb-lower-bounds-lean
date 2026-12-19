import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t216322 : CertTree := (.conflictDup 4 6 6 10)
theorem t216322_ok : checkTreeNode 11 72 14 [5,1,0,4,8,13,2,9,7,3] [] [] t216322 = true := by
  decide +kernel
def t216321 : CertTree := (.conflictDup 0 3 7 10)
theorem t216321_ok : checkTreeNode 11 72 14 [5,1,13,4,8,0,2,9,7,3] [] [] t216321 = true := by
  decide +kernel
def t216320 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216320_ok : checkTreeNode 11 72 14 [5,1,0,4,8,0,2,9,7,3] [13] [] t216320 = true := by
  decide +kernel
def t216319 : CertTree := (.conflictDup 3 7 7 10)
theorem t216319_ok : checkTreeNode 11 72 14 [5,1,0,4,8,9,2,13,7,3] [] [] t216319 = true := by
  decide +kernel
def t216318 : CertTree := (.conflictDup 0 3 4 7)
theorem t216318_ok : checkTreeNode 11 72 14 [5,1,13,4,8,9,2,0,7,3] [] [] t216318 = true := by
  decide +kernel
def t216317 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216317_ok : checkTreeNode 11 72 14 [5,1,0,4,8,9,2,0,7,3] [13] [] t216317 = true := by
  decide +kernel
def t216316 : CertTree := (.conflictDup 4 6 7 10)
theorem t216316_ok : checkTreeNode 11 72 14 [5,1,0,4,7,13,2,8,9,3] [] [] t216316 = true := by
  decide +kernel
def t216315 : CertTree := (.conflictDup 2 4 7 9)
theorem t216315_ok : checkTreeNode 11 72 14 [5,1,13,4,7,0,2,8,9,3] [] [] t216315 = true := by
  decide +kernel
def t216314 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216314_ok : checkTreeNode 11 72 14 [5,1,0,4,7,0,2,8,9,3] [13] [] t216314 = true := by
  decide +kernel
def t216313 : CertTree := (.conflictDup 4 6 6 8)
theorem t216313_ok : checkTreeNode 11 72 14 [5,1,0,4,7,8,2,13,9,3] [] [] t216313 = true := by
  decide +kernel
def t216312 : CertTree := (.conflictDup 2 4 4 7)
theorem t216312_ok : checkTreeNode 11 72 14 [5,1,13,4,7,8,2,0,9,3] [] [] t216312 = true := by
  decide +kernel
def t216311 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216311_ok : checkTreeNode 11 72 14 [5,1,0,4,7,8,2,0,9,3] [13] [] t216311 = true := by
  decide +kernel
def t200031 : CertTree := (.conflictDup 4 6 6 9)
theorem t200031_ok : checkTreeNode 11 72 13 [6,1,0,4,10,9,2,12,5,3] [] [] t200031 = true := by
  decide +kernel
def t200030 : CertTree := (.conflictDup 0 3 4 6)
theorem t200030_ok : checkTreeNode 11 72 13 [6,1,12,4,10,9,2,0,5,3] [] [] t200030 = true := by
  decide +kernel
def t200029 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200029_ok : checkTreeNode 11 72 13 [6,1,0,4,10,9,2,0,5,3] [12] [] t200029 = true := by
  decide +kernel
def t200028 : CertTree := (.branch false t216320 [(2,t216321),(5,t216322)])
theorem t200028_ok : checkTreeNode 11 72 13 [5,1,0,4,8,0,2,9,7,3] [] [] t200028 = true := by
  dsimp only [t200028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216320_ok,t216321_ok,t216322_ok]
  decide +kernel
def t200027 : CertTree := (.branch false t216317 [(2,t216318),(7,t216319)])
theorem t200027_ok : checkTreeNode 11 72 13 [5,1,0,4,8,9,2,0,7,3] [] [] t200027 = true := by
  dsimp only [t200027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216317_ok,t216318_ok,t216319_ok]
  decide +kernel
def t200026 : CertTree := (.conflictDup 3 5 5 7)
theorem t200026_ok : checkTreeNode 11 72 13 [5,1,0,4,10,12,2,7,8,3] [] [] t200026 = true := by
  decide +kernel
def t200025 : CertTree := (.conflictDup 0 3 7 10)
theorem t200025_ok : checkTreeNode 11 72 13 [5,1,12,4,10,0,2,7,8,3] [] [] t200025 = true := by
  decide +kernel
def t200024 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200024_ok : checkTreeNode 11 72 13 [5,1,0,4,10,0,2,7,8,3] [12] [] t200024 = true := by
  decide +kernel
def t200023 : CertTree := (.conflictDup 3 7 7 10)
theorem t200023_ok : checkTreeNode 11 72 13 [5,1,0,4,10,7,2,12,8,3] [] [] t200023 = true := by
  decide +kernel
def t200022 : CertTree := (.conflictDup 1 4 4 6)
theorem t200022_ok : checkTreeNode 11 72 13 [5,1,12,4,10,7,2,0,8,3] [] [] t200022 = true := by
  decide +kernel
def t200021 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200021_ok : checkTreeNode 11 72 13 [5,1,0,4,10,7,2,0,8,3] [12] [] t200021 = true := by
  decide +kernel
def t200020 : CertTree := (.branch false t216314 [(2,t216315),(5,t216316)])
theorem t200020_ok : checkTreeNode 11 72 13 [5,1,0,4,7,0,2,8,9,3] [] [] t200020 = true := by
  dsimp only [t200020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216314_ok,t216315_ok,t216316_ok]
  decide +kernel
def t200019 : CertTree := (.branch false t216311 [(2,t216312),(7,t216313)])
theorem t200019_ok : checkTreeNode 11 72 13 [5,1,0,4,7,8,2,0,9,3] [] [] t200019 = true := by
  dsimp only [t200019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216311_ok,t216312_ok,t216313_ok]
  decide +kernel
def t172926 : CertTree := (.branch false t200029 [(2,t200030),(7,t200031)])
theorem t172926_ok : checkTreeNode 11 72 12 [6,1,0,4,10,9,2,0,5,3] [] [] t172926 = true := by
  dsimp only [t172926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200029_ok,t200030_ok,t200031_ok]
  decide +kernel
def t172925 : CertTree := (.conflictDup 4 6 6 10)
theorem t172925_ok : checkTreeNode 11 72 12 [6,1,0,4,9,11,2,10,5,3] [] [] t172925 = true := by
  decide +kernel
def t172924 : CertTree := (.conflictDup 0 3 7 10)
theorem t172924_ok : checkTreeNode 11 72 12 [6,1,11,4,9,0,2,10,5,3] [] [] t172924 = true := by
  decide +kernel
def t172923 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172923_ok : checkTreeNode 11 72 12 [6,1,0,4,9,0,2,10,5,3] [11] [] t172923 = true := by
  decide +kernel
def t172922 : CertTree := (.conflictDup 4 6 7 10)
theorem t172922_ok : checkTreeNode 11 72 12 [6,1,0,4,9,10,2,11,5,3] [] [] t172922 = true := by
  decide +kernel
def t172921 : CertTree := (.conflictDup 1 3 5 7)
theorem t172921_ok : checkTreeNode 11 72 12 [6,1,11,4,9,10,2,0,5,3] [] [] t172921 = true := by
  decide +kernel
def t172920 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172920_ok : checkTreeNode 11 72 12 [6,1,0,4,9,10,2,0,5,3] [11] [] t172920 = true := by
  decide +kernel
def t172919 : CertTree := (.advance 3 5 t200028)
theorem t172919_ok : checkTreeNode 11 72 12 [5,1,0,4,8,0,2,9,7,3] [] [] t172919 = true := by
  dsimp only [t172919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200028_ok]
  decide +kernel
def t172918 : CertTree := (.advance 3 5 t200027)
theorem t172918_ok : checkTreeNode 11 72 12 [5,1,0,4,8,9,2,0,7,3] [] [] t172918 = true := by
  dsimp only [t172918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200027_ok]
  decide +kernel
def t172917 : CertTree := (.branch false t200024 [(2,t200025),(5,t200026)])
theorem t172917_ok : checkTreeNode 11 72 12 [5,1,0,4,10,0,2,7,8,3] [] [] t172917 = true := by
  dsimp only [t172917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200024_ok,t200025_ok,t200026_ok]
  decide +kernel
def t172916 : CertTree := (.conflictDup 5 7 8 10)
theorem t172916_ok : checkTreeNode 11 72 12 [5,1,0,4,8,11,2,7,10,3] [] [] t172916 = true := by
  decide +kernel
def t172915 : CertTree := (.conflictDup 0 3 7 9)
theorem t172915_ok : checkTreeNode 11 72 12 [5,1,11,4,8,0,2,7,10,3] [] [] t172915 = true := by
  decide +kernel
def t172914 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172914_ok : checkTreeNode 11 72 12 [5,1,0,4,8,0,2,7,10,3] [11] [] t172914 = true := by
  decide +kernel
def t172913 : CertTree := (.branch false t200021 [(2,t200022),(7,t200023)])
theorem t172913_ok : checkTreeNode 11 72 12 [5,1,0,4,10,7,2,0,8,3] [] [] t172913 = true := by
  dsimp only [t172913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200021_ok,t200022_ok,t200023_ok]
  decide +kernel
def t172912 : CertTree := (.advance 8 10 t200020)
theorem t172912_ok : checkTreeNode 11 72 12 [5,1,0,4,7,0,2,8,9,3] [] [] t172912 = true := by
  dsimp only [t172912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200020_ok]
  decide +kernel
def t172911 : CertTree := (.advance 8 10 t200019)
theorem t172911_ok : checkTreeNode 11 72 12 [5,1,0,4,7,8,2,0,9,3] [] [] t172911 = true := by
  dsimp only [t172911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200019_ok]
  decide +kernel
def t137909 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t137909_ok : checkTreeNode 11 72 11 [6,1,0,4,0,10,2,9,5,3] [] [] t137909 = true := by
  decide +kernel
def t137908 : CertTree := (.conflictDup 3 5 7 9)
theorem t137908_ok : checkTreeNode 11 72 11 [6,1,0,4,10,0,2,9,5,3] [] [] t137908 = true := by
  decide +kernel
def t137907 : CertTree := (.conflictDup 0 3 7 10)
theorem t137907_ok : checkTreeNode 11 72 11 [6,1,10,4,0,0,2,9,5,3] [] [] t137907 = true := by
  decide +kernel
def t137906 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137906_ok : checkTreeNode 11 72 11 [6,1,0,4,0,0,2,9,5,3] [10] [] t137906 = true := by
  decide +kernel
def t137905 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t137905_ok : checkTreeNode 11 72 11 [6,1,0,4,0,9,2,10,5,3] [] [] t137905 = true := by
  decide +kernel
def t137904 : CertTree := (.advance 5 7 t172926)
theorem t137904_ok : checkTreeNode 11 72 11 [6,1,0,4,10,9,2,0,5,3] [] [] t137904 = true := by
  dsimp only [t137904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172926_ok]
  decide +kernel
def t137903 : CertTree := (.conflictDup 1 3 5 7)
theorem t137903_ok : checkTreeNode 11 72 11 [6,1,10,4,0,9,2,0,5,3] [] [] t137903 = true := by
  decide +kernel
def t137902 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137902_ok : checkTreeNode 11 72 11 [6,1,0,4,0,9,2,0,5,3] [10] [] t137902 = true := by
  decide +kernel
def t137901 : CertTree := (.branch false t172923 [(2,t172924),(5,t172925)])
theorem t137901_ok : checkTreeNode 11 72 11 [6,1,0,4,9,0,2,10,5,3] [] [] t137901 = true := by
  dsimp only [t137901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172923_ok,t172924_ok,t172925_ok]
  decide +kernel
def t137900 : CertTree := (.branch false t172920 [(2,t172921),(7,t172922)])
theorem t137900_ok : checkTreeNode 11 72 11 [6,1,0,4,9,10,2,0,5,3] [] [] t137900 = true := by
  dsimp only [t137900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172920_ok,t172921_ok,t172922_ok]
  decide +kernel
def t137899 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t137899_ok : checkTreeNode 11 72 11 [6,1,10,4,9,0,2,0,5,3] [] [] t137899 = true := by
  decide +kernel
def t137898 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t137898_ok : checkTreeNode 11 72 11 [6,1,0,4,9,0,2,0,5,3] [10] [] t137898 = true := by
  decide +kernel
def t137897 : CertTree := (.advance 6 8 t172919)
theorem t137897_ok : checkTreeNode 11 72 11 [5,1,0,4,8,0,2,9,7,3] [] [] t137897 = true := by
  dsimp only [t137897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172919_ok]
  decide +kernel
def t137896 : CertTree := (.advance 5 7 t172918)
theorem t137896_ok : checkTreeNode 11 72 11 [5,1,0,4,8,9,2,0,7,3] [] [] t137896 = true := by
  dsimp only [t137896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172918_ok]
  decide +kernel
def t137895 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t137895_ok : checkTreeNode 11 72 11 [5,1,0,4,0,10,2,7,8,3] [] [] t137895 = true := by
  decide +kernel
def t137894 : CertTree := (.advance 8 10 t172917)
theorem t137894_ok : checkTreeNode 11 72 11 [5,1,0,4,10,0,2,7,8,3] [] [] t137894 = true := by
  dsimp only [t137894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172917_ok]
  decide +kernel
def t137893 : CertTree := (.conflictDup 1 3 8 10)
theorem t137893_ok : checkTreeNode 11 72 11 [5,1,10,4,0,0,2,7,8,3] [] [] t137893 = true := by
  decide +kernel
def t137892 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137892_ok : checkTreeNode 11 72 11 [5,1,0,4,0,0,2,7,8,3] [10] [] t137892 = true := by
  decide +kernel
def t137891 : CertTree := (.branch false t172914 [(2,t172915),(5,t172916)])
theorem t137891_ok : checkTreeNode 11 72 11 [5,1,0,4,8,0,2,7,10,3] [] [] t137891 = true := by
  dsimp only [t137891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172914_ok,t172915_ok,t172916_ok]
  decide +kernel
def t137890 : CertTree := (.conflictDup 3 5 5 7)
theorem t137890_ok : checkTreeNode 11 72 11 [5,1,0,4,8,10,2,7,0,3] [] [] t137890 = true := by
  decide +kernel
def t137889 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t137889_ok : checkTreeNode 11 72 11 [5,1,10,4,8,0,2,7,0,3] [] [] t137889 = true := by
  decide +kernel
def t137888 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t137888_ok : checkTreeNode 11 72 11 [5,1,0,4,8,0,2,7,0,3] [10] [] t137888 = true := by
  decide +kernel
def t137887 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137887_ok : checkTreeNode 11 72 11 [5,1,0,4,0,7,2,10,8,3] [] [] t137887 = true := by
  decide +kernel
def t137886 : CertTree := (.advance 8 10 t172913)
theorem t137886_ok : checkTreeNode 11 72 11 [5,1,0,4,10,7,2,0,8,3] [] [] t137886 = true := by
  dsimp only [t137886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172913_ok]
  decide +kernel
def t137885 : CertTree := (.conflictDup 1 3 8 10)
theorem t137885_ok : checkTreeNode 11 72 11 [5,1,10,4,0,7,2,0,8,3] [] [] t137885 = true := by
  decide +kernel
def t137884 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137884_ok : checkTreeNode 11 72 11 [5,1,0,4,0,7,2,0,8,3] [10] [] t137884 = true := by
  decide +kernel
def t137883 : CertTree := (.advance 3 5 t172912)
theorem t137883_ok : checkTreeNode 11 72 11 [5,1,0,4,7,0,2,8,9,3] [] [] t137883 = true := by
  dsimp only [t137883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172912_ok]
  decide +kernel
def t137882 : CertTree := (.advance 3 5 t172911)
theorem t137882_ok : checkTreeNode 11 72 11 [5,1,0,4,7,8,2,0,9,3] [] [] t137882 = true := by
  dsimp only [t137882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172911_ok]
  decide +kernel
def t99035 : CertTree := (.branch false t137906 [(2,t137907),(4,t137908),(5,t137909)])
theorem t99035_ok : checkTreeNode 11 72 10 [6,1,0,4,0,0,2,9,5,3] [] [] t99035 = true := by
  dsimp only [t99035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137906_ok,t137907_ok,t137908_ok,t137909_ok]
  decide +kernel
def t99034 : CertTree := (.branch false t137902 [(2,t137903),(4,t137904),(7,t137905)])
theorem t99034_ok : checkTreeNode 11 72 10 [6,1,0,4,0,9,2,0,5,3] [] [] t99034 = true := by
  dsimp only [t99034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137902_ok,t137903_ok,t137904_ok,t137905_ok]
  decide +kernel
def t99033 : CertTree := (.branch false t137898 [(2,t137899),(5,t137900),(7,t137901)])
theorem t99033_ok : checkTreeNode 11 72 10 [6,1,0,4,9,0,2,0,5,3] [] [] t99033 = true := by
  dsimp only [t99033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137898_ok,t137899_ok,t137900_ok,t137901_ok]
  decide +kernel
def t99032 : CertTree := (.dual 8 [(1,p 0x54941c7962948),(3,p 0x84207962948)] [])
theorem t99032_ok : checkTreeNode 11 72 10 [6,1,9,4,0,0,2,0,5,3] [] [] t99032 = true := by
  decide +kernel
def t99031 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t99031_ok : checkTreeNode 11 72 10 [6,1,0,4,0,0,2,0,5,3] [9] [] t99031 = true := by
  decide +kernel
def t99030 : CertTree := (.advance 8 10 t137897)
theorem t99030_ok : checkTreeNode 11 72 10 [5,1,0,4,8,0,2,9,7,3] [] [] t99030 = true := by
  dsimp only [t99030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137897_ok]
  decide +kernel
def t99029 : CertTree := (.advance 8 10 t137896)
theorem t99029_ok : checkTreeNode 11 72 10 [5,1,0,4,8,9,2,0,7,3] [] [] t99029 = true := by
  dsimp only [t99029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137896_ok]
  decide +kernel
def t99028 : CertTree := (.conflictDup 1 3 8 10)
theorem t99028_ok : checkTreeNode 11 72 10 [5,1,9,4,8,0,2,0,7,3] [] [] t99028 = true := by
  decide +kernel
def t99027 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t99027_ok : checkTreeNode 11 72 10 [5,1,0,4,8,0,2,0,7,3] [9] [] t99027 = true := by
  decide +kernel
def t99026 : CertTree := (.branch false t137892 [(2,t137893),(4,t137894),(5,t137895)])
theorem t99026_ok : checkTreeNode 11 72 10 [5,1,0,4,0,0,2,7,8,3] [] [] t99026 = true := by
  dsimp only [t99026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137892_ok,t137893_ok,t137894_ok,t137895_ok]
  decide +kernel
def t99025 : CertTree := (.branch false t137888 [(2,t137889),(5,t137890),(8,t137891)])
theorem t99025_ok : checkTreeNode 11 72 10 [5,1,0,4,8,0,2,7,0,3] [] [] t99025 = true := by
  dsimp only [t99025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137888_ok,t137889_ok,t137890_ok,t137891_ok]
  decide +kernel
def t99024 : CertTree := (.branch false t137884 [(2,t137885),(4,t137886),(7,t137887)])
theorem t99024_ok : checkTreeNode 11 72 10 [5,1,0,4,0,7,2,0,8,3] [] [] t99024 = true := by
  dsimp only [t99024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137884_ok,t137885_ok,t137886_ok,t137887_ok]
  decide +kernel
def t99023 : CertTree := (.advance 6 8 t137883)
theorem t99023_ok : checkTreeNode 11 72 10 [5,1,0,4,7,0,2,8,9,3] [] [] t99023 = true := by
  dsimp only [t99023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137883_ok]
  decide +kernel
def t99022 : CertTree := (.conflictDup 3 5 5 7)
theorem t99022_ok : checkTreeNode 11 72 10 [5,1,0,4,7,9,2,8,0,3] [] [] t99022 = true := by
  decide +kernel
def t99021 : CertTree := (.conflictDup 1 3 6 8)
theorem t99021_ok : checkTreeNode 11 72 10 [5,1,9,4,7,0,2,8,0,3] [] [] t99021 = true := by
  decide +kernel
def t99020 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t99020_ok : checkTreeNode 11 72 10 [5,1,0,4,7,0,2,8,0,3] [9] [] t99020 = true := by
  decide +kernel
def t99019 : CertTree := (.advance 5 7 t137882)
theorem t99019_ok : checkTreeNode 11 72 10 [5,1,0,4,7,8,2,0,9,3] [] [] t99019 = true := by
  dsimp only [t99019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137882_ok]
  decide +kernel
def t99018 : CertTree := (.conflictDup 3 5 6 8)
theorem t99018_ok : checkTreeNode 11 72 10 [5,1,0,4,7,8,2,9,0,3] [] [] t99018 = true := by
  decide +kernel
def t99017 : CertTree := (.conflictDup 1 3 5 7)
theorem t99017_ok : checkTreeNode 11 72 10 [5,1,9,4,7,8,2,0,0,3] [] [] t99017 = true := by
  decide +kernel
def t99016 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t99016_ok : checkTreeNode 11 72 10 [5,1,0,4,7,8,2,0,0,3] [9] [] t99016 = true := by
  decide +kernel
def t60950 : CertTree := (.branch false t99031 [(2,t99032),(4,t99033),(5,t99034),(7,t99035)])
theorem t60950_ok : checkTreeNode 11 72 9 [6,1,0,4,0,0,2,0,5,3] [] [] t60950 = true := by
  dsimp only [t60950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99031_ok,t99032_ok,t99033_ok,t99034_ok,t99035_ok]
  decide +kernel
def t60949 : CertTree := (.conflictDup 6 8 8 10)
theorem t60949_ok : checkTreeNode 11 72 9 [5,1,0,4,0,0,2,8,7,3] [] [] t60949 = true := by
  decide +kernel
def t60948 : CertTree := (.conflictDup 5 7 8 10)
theorem t60948_ok : checkTreeNode 11 72 9 [5,1,0,4,0,8,2,0,7,3] [] [] t60948 = true := by
  decide +kernel
def t60947 : CertTree := (.branch false t99027 [(2,t99028),(5,t99029),(7,t99030)])
theorem t60947_ok : checkTreeNode 11 72 9 [5,1,0,4,8,0,2,0,7,3] [] [] t60947 = true := by
  dsimp only [t60947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99027_ok,t99028_ok,t99029_ok,t99030_ok]
  decide +kernel
def t60946 : CertTree := (.dual 2 [(1,p 0x1121071e294a)] [])
theorem t60946_ok : checkTreeNode 11 72 9 [5,1,8,4,0,0,2,0,7,3] [] [] t60946 = true := by
  decide +kernel
def t60945 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t60945_ok : checkTreeNode 11 72 9 [5,1,0,4,0,0,2,0,7,3] [8] [] t60945 = true := by
  decide +kernel
def t60944 : CertTree := (.advance 6 8 t99026)
theorem t60944_ok : checkTreeNode 11 72 9 [5,1,0,4,0,0,2,7,8,3] [] [] t60944 = true := by
  dsimp only [t60944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99026_ok]
  decide +kernel
def t60943 : CertTree := (.dual 20 [(1,p 0x54a4a0524e25262239482c518820c2),(1,p 0x54a4a0524e252622394824418820c2),(1,p 0x2a525029271e294824418820c2)] [])
theorem t60943_ok : checkTreeNode 11 72 9 [5,1,0,4,0,8,2,7,0,3] [] [] t60943 = true := by
  decide +kernel
def t60942 : CertTree := (.advance 6 8 t99025)
theorem t60942_ok : checkTreeNode 11 72 9 [5,1,0,4,8,0,2,7,0,3] [] [] t60942 = true := by
  dsimp only [t60942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99025_ok]
  decide +kernel
def t60941 : CertTree := (.conflictDup 1 3 6 8)
theorem t60941_ok : checkTreeNode 11 72 9 [5,1,8,4,0,0,2,7,0,3] [] [] t60941 = true := by
  decide +kernel
def t60940 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t60940_ok : checkTreeNode 11 72 9 [5,1,0,4,0,0,2,7,0,3] [8] [] t60940 = true := by
  decide +kernel
def t60939 : CertTree := (.advance 5 7 t99024)
theorem t60939_ok : checkTreeNode 11 72 9 [5,1,0,4,0,7,2,0,8,3] [] [] t60939 = true := by
  dsimp only [t60939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99024_ok]
  decide +kernel
def t60938 : CertTree := (.dual 20 [(1,p 0x54a4a0524e25262239482c518820c2),(1,p 0x54a4a0524e252622394824418820c2),(1,p 0x2a525029271e294824418820c2)] [])
theorem t60938_ok : checkTreeNode 11 72 9 [5,1,0,4,0,7,2,8,0,3] [] [] t60938 = true := by
  decide +kernel
def t60937 : CertTree := (.dual 9997 [(476,p 0x555290714830941442083c718828c2),(476,p 0x2aa948389418420a2c518820c2),(2381,p 0x4a52)] [])
theorem t60937_ok : checkTreeNode 11 72 9 [5,1,0,4,8,7,2,0,0,3] [] [] t60937 = true := by
  decide +kernel
def t60936 : CertTree := (.conflictDup 1 3 5 7)
theorem t60936_ok : checkTreeNode 11 72 9 [5,1,8,4,0,7,2,0,0,3] [] [] t60936 = true := by
  decide +kernel
def t60935 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t60935_ok : checkTreeNode 11 72 9 [5,1,0,4,0,7,2,0,0,3] [8] [] t60935 = true := by
  decide +kernel
def t60934 : CertTree := (.conflictDup 3 5 8 10)
theorem t60934_ok : checkTreeNode 11 72 9 [5,1,0,4,7,0,2,0,8,3] [] [] t60934 = true := by
  decide +kernel
def t60933 : CertTree := (.branch false t99020 [(2,t99021),(5,t99022),(8,t99023)])
theorem t60933_ok : checkTreeNode 11 72 9 [5,1,0,4,7,0,2,8,0,3] [] [] t60933 = true := by
  dsimp only [t60933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99020_ok,t99021_ok,t99022_ok,t99023_ok]
  decide +kernel
def t60932 : CertTree := (.branch false t99016 [(2,t99017),(7,t99018),(8,t99019)])
theorem t60932_ok : checkTreeNode 11 72 9 [5,1,0,4,7,8,2,0,0,3] [] [] t60932 = true := by
  dsimp only [t60932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99016_ok,t99017_ok,t99018_ok,t99019_ok]
  decide +kernel
def t60931 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t60931_ok : checkTreeNode 11 72 9 [5,1,8,4,7,0,2,0,0,3] [] [] t60931 = true := by
  decide +kernel
def t60930 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t60930_ok : checkTreeNode 11 72 9 [5,1,0,4,7,0,2,0,0,3] [8] [] t60930 = true := by
  decide +kernel
def t31113 : CertTree := (.advance 8 10 t60950)
theorem t31113_ok : checkTreeNode 11 72 8 [6,1,0,4,0,0,2,0,5,3] [] [] t31113 = true := by
  dsimp only [t31113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60950_ok]
  decide +kernel
def t31112 : CertTree := (.branch false t60945 [(2,t60946),(4,t60947),(5,t60948),(7,t60949)])
theorem t31112_ok : checkTreeNode 11 72 8 [5,1,0,4,0,0,2,0,7,3] [] [] t31112 = true := by
  dsimp only [t31112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60945_ok,t60946_ok,t60947_ok,t60948_ok,t60949_ok]
  decide +kernel
def t31111 : CertTree := (.branch false t60940 [(2,t60941),(4,t60942),(5,t60943),(8,t60944)])
theorem t31111_ok : checkTreeNode 11 72 8 [5,1,0,4,0,0,2,7,0,3] [] [] t31111 = true := by
  dsimp only [t31111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60940_ok,t60941_ok,t60942_ok,t60943_ok,t60944_ok]
  decide +kernel
def t31110 : CertTree := (.branch false t60935 [(2,t60936),(4,t60937),(7,t60938),(8,t60939)])
theorem t31110_ok : checkTreeNode 11 72 8 [5,1,0,4,0,7,2,0,0,3] [] [] t31110 = true := by
  dsimp only [t31110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60935_ok,t60936_ok,t60937_ok,t60938_ok,t60939_ok]
  decide +kernel
def t31109 : CertTree := (.branch false t60930 [(2,t60931),(5,t60932),(7,t60933),(8,t60934)])
theorem t31109_ok : checkTreeNode 11 72 8 [5,1,0,4,7,0,2,0,0,3] [] [] t31109 = true := by
  dsimp only [t31109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60930_ok,t60931_ok,t60932_ok,t60933_ok,t60934_ok]
  decide +kernel
def t31108 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t31108_ok : checkTreeNode 11 72 8 [5,1,7,4,0,0,2,0,0,3] [] [] t31108 = true := by
  decide +kernel
def t31107 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t31107_ok : checkTreeNode 11 72 8 [5,1,0,4,0,0,2,0,0,3] [7] [] t31107 = true := by
  decide +kernel
def t13016 : CertTree := (.conflictDup 6 8 8 10)
theorem t13016_ok : checkTreeNode 11 72 7 [0,1,0,4,0,0,2,6,5,3] [] [] t13016 = true := by
  decide +kernel
def t13015 : CertTree := (.conflictDup 5 7 8 10)
theorem t13015_ok : checkTreeNode 11 72 7 [0,1,0,4,0,6,2,0,5,3] [] [] t13015 = true := by
  decide +kernel
def t13014 : CertTree := (.dual 10003 [(179,p 0x54a41ca94628931058a3109),(1071,p 0x54a41c88e628731058a3109),(2500,p 0x5)] [])
theorem t13014_ok : checkTreeNode 11 72 7 [0,1,0,4,6,0,2,0,5,3] [] [] t13014 = true := by
  decide +kernel
def t13013 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a30a510b),(2,p 0x2a520e44f18a40a5189),(2,p 0x29081e68a5207),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t13013_ok : checkTreeNode 11 72 7 [0,1,6,4,0,0,2,0,5,3] [] [] t13013 = true := by
  decide +kernel
def t13012 : CertTree := (.advance 0 2 t31113)
theorem t13012_ok : checkTreeNode 11 72 7 [6,1,0,4,0,0,2,0,5,3] [] [] t13012 = true := by
  dsimp only [t13012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31113_ok]
  decide +kernel
def t13011 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t13011_ok : checkTreeNode 11 72 7 [0,1,0,4,0,0,2,0,5,3] [6] [] t13011 = true := by
  decide +kernel
def t13010 : CertTree := (.branch false t31107 [(2,t31108),(4,t31109),(5,t31110),(7,t31111),(8,t31112)])
theorem t13010_ok : checkTreeNode 11 72 7 [5,1,0,4,0,0,2,0,0,3] [] [] t13010 = true := by
  dsimp only [t13010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31107_ok,t31108_ok,t31109_ok,t31110_ok,t31111_ok,t31112_ok]
  decide +kernel
def t4168 : CertTree := (.branch false t13011 [(0,t13012),(2,t13013),(4,t13014),(5,t13015),(7,t13016)])
theorem t4168_ok : checkTreeNode 11 72 6 [0,1,0,4,0,0,2,0,5,3] [] [] t4168 = true := by
  dsimp only [t4168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13011_ok,t13012_ok,t13013_ok,t13014_ok,t13015_ok,t13016_ok]
  decide +kernel
def t4167 : CertTree := (.dual 9999 [(485,p 0x15292814939544829058a310b),(389,p 0x1529281493913c62905883109),(582,p 0x1529281493913452904883107),(292,p 0x94a458a5205)] [])
theorem t4167_ok : checkTreeNode 11 72 6 [0,1,0,4,0,0,2,5,0,3] [] [] t4167 = true := by
  decide +kernel
def t4166 : CertTree := (.dual 8 [(1,p 0x1554a41c4a0c3c729058a3109),(1,p 0x129485)] [])
theorem t4166_ok : checkTreeNode 11 72 6 [0,1,0,4,0,5,2,0,0,3] [] [] t4166 = true := by
  decide +kernel
def t4165 : CertTree := (.dual 8 [(1,p 0x1554a41c890628731058a3109),(1,p 0x149485)] [])
theorem t4165_ok : checkTreeNode 11 72 6 [0,1,0,4,5,0,2,0,0,3] [] [] t4165 = true := by
  decide +kernel
def t4164 : CertTree := (.dual 10000 [(1111,p 0x1554a41c89e294814a30a5109),(1111,p 0x1544841c78c5287),(556,p 0xa4a478a5287),(555,p 0xa5283)] [])
theorem t4164_ok : checkTreeNode 11 72 6 [0,1,5,4,0,0,2,0,0,3] [] [] t4164 = true := by
  decide +kernel
def t4163 : CertTree := (.advance 0 2 t13010)
theorem t4163_ok : checkTreeNode 11 72 6 [5,1,0,4,0,0,2,0,0,3] [] [] t4163 = true := by
  dsimp only [t4163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13010_ok]
  decide +kernel
def t4162 : CertTree := (.dual 30 [(1,p 0x2aa94839544729068a310b),(2,p 0x2aa9483913c62905883109),(2,p 0xa94840f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t4162_ok : checkTreeNode 11 72 6 [0,1,0,4,0,0,2,0,0,3] [5] [] t4162 = true := by
  decide +kernel
def t1007 : CertTree := (.branch false t4162 [(0,t4163),(2,t4164),(4,t4165),(5,t4166),(7,t4167),(8,t4168)])
theorem t1007_ok : checkTreeNode 11 72 5 [0,1,0,4,0,0,2,0,0,3] [] [] t1007 = true := by
  dsimp only [t1007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4162_ok,t4163_ok,t4164_ok,t4165_ok,t4166_ok,t4167_ok,t4168_ok]
  decide +kernel
end Pure11L72
