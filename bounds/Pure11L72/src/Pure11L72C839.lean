import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224229 : CertTree := (.conflictDup 4 7 7 10)
theorem t224229_ok : checkTreeNode 11 72 15 [4,1,7,0,6,14,2,9,10,3] [] [] t224229 = true := by
  decide +kernel
def t224228 : CertTree := (.conflictDup 1 4 7 10)
theorem t224228_ok : checkTreeNode 11 72 15 [4,1,7,14,6,0,2,9,10,3] [] [] t224228 = true := by
  decide +kernel
def t224227 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t224227_ok : checkTreeNode 11 72 15 [4,1,7,0,6,0,2,9,10,3] [14] [] t224227 = true := by
  decide +kernel
def t216286 : CertTree := (.branch false t224227 [(3,t224228),(5,t224229)])
theorem t216286_ok : checkTreeNode 11 72 14 [4,1,7,0,6,0,2,9,10,3] [] [] t216286 = true := by
  dsimp only [t216286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224227_ok,t224228_ok,t224229_ok]
  decide +kernel
def t216285 : CertTree := (.conflictDup 3 5 5 8)
theorem t216285_ok : checkTreeNode 11 72 14 [4,1,0,6,13,10,2,7,8,3] [] [] t216285 = true := by
  decide +kernel
def t216284 : CertTree := (.conflictDup 0 3 7 10)
theorem t216284_ok : checkTreeNode 11 72 14 [4,1,13,6,0,10,2,7,8,3] [] [] t216284 = true := by
  decide +kernel
def t216283 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t216283_ok : checkTreeNode 11 72 14 [4,1,0,6,0,10,2,7,8,3] [13] [] t216283 = true := by
  decide +kernel
def t216282 : CertTree := (.conflictDup 0 3 7 10)
theorem t216282_ok : checkTreeNode 11 72 14 [4,1,13,6,10,12,2,7,8,3] [] [] t216282 = true := by
  decide +kernel
def t216281 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216281_ok : checkTreeNode 11 72 14 [4,1,0,6,10,12,2,7,8,3] [13] [] t216281 = true := by
  decide +kernel
def t216280 : CertTree := (.conflictDup 4 6 6 9)
theorem t216280_ok : checkTreeNode 11 72 14 [4,1,0,6,13,7,2,10,8,3] [] [] t216280 = true := by
  decide +kernel
def t216279 : CertTree := (.conflictDup 0 3 7 9)
theorem t216279_ok : checkTreeNode 11 72 14 [4,1,13,6,0,7,2,10,8,3] [] [] t216279 = true := by
  decide +kernel
def t216278 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t216278_ok : checkTreeNode 11 72 14 [4,1,0,6,0,7,2,10,8,3] [13] [] t216278 = true := by
  decide +kernel
def t199977 : CertTree := (.conflictDup 4 6 6 9)
theorem t199977_ok : checkTreeNode 11 72 13 [4,1,0,8,6,12,2,9,7,3] [] [] t199977 = true := by
  decide +kernel
def t199976 : CertTree := (.conflictDup 1 4 6 10)
theorem t199976_ok : checkTreeNode 11 72 13 [4,1,12,8,6,0,2,9,7,3] [] [] t199976 = true := by
  decide +kernel
def t199975 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199975_ok : checkTreeNode 11 72 13 [4,1,0,8,6,0,2,9,7,3] [12] [] t199975 = true := by
  decide +kernel
def t199974 : CertTree := (.conflictDup 3 5 6 8)
theorem t199974_ok : checkTreeNode 11 72 13 [4,1,0,8,6,9,2,12,7,3] [] [] t199974 = true := by
  decide +kernel
def t199973 : CertTree := (.conflictDup 0 3 4 7)
theorem t199973_ok : checkTreeNode 11 72 13 [4,1,12,8,6,9,2,0,7,3] [] [] t199973 = true := by
  decide +kernel
def t199972 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199972_ok : checkTreeNode 11 72 13 [4,1,0,8,6,9,2,0,7,3] [12] [] t199972 = true := by
  decide +kernel
def t199971 : CertTree := (.conflictDup 2 4 7 9)
theorem t199971_ok : checkTreeNode 11 72 13 [4,1,8,11,6,0,2,12,7,3] [] [] t199971 = true := by
  decide +kernel
def t199970 : CertTree := (.conflictDup 1 4 4 7)
theorem t199970_ok : checkTreeNode 11 72 13 [4,1,8,11,6,12,2,0,7,3] [] [] t199970 = true := by
  decide +kernel
def t199969 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t199969_ok : checkTreeNode 11 72 13 [4,1,8,11,6,0,2,0,7,3] [12] [] t199969 = true := by
  decide +kernel
def t199968 : CertTree := (.conflictDup 4 6 7 10)
theorem t199968_ok : checkTreeNode 11 72 13 [4,1,0,10,6,12,2,7,8,3] [] [] t199968 = true := by
  decide +kernel
def t199967 : CertTree := (.conflictDup 0 3 6 9)
theorem t199967_ok : checkTreeNode 11 72 13 [4,1,12,10,6,0,2,7,8,3] [] [] t199967 = true := by
  decide +kernel
def t199966 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199966_ok : checkTreeNode 11 72 13 [4,1,0,10,6,0,2,7,8,3] [12] [] t199966 = true := by
  decide +kernel
def t199965 : CertTree := (.conflictDup 3 6 7 10)
theorem t199965_ok : checkTreeNode 11 72 13 [4,1,0,10,6,7,2,12,8,3] [] [] t199965 = true := by
  decide +kernel
def t199964 : CertTree := (.conflictDup 1 3 4 6)
theorem t199964_ok : checkTreeNode 11 72 13 [4,1,12,10,6,7,2,0,8,3] [] [] t199964 = true := by
  decide +kernel
def t199963 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199963_ok : checkTreeNode 11 72 13 [4,1,0,10,6,7,2,0,8,3] [12] [] t199963 = true := by
  decide +kernel
def t199962 : CertTree := (.advance 8 10 t216286)
theorem t199962_ok : checkTreeNode 11 72 13 [4,1,7,0,6,0,2,9,10,3] [] [] t199962 = true := by
  dsimp only [t199962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216286_ok]
  decide +kernel
def t199961 : CertTree := (.conflictDup 3 5 5 7)
theorem t199961_ok : checkTreeNode 11 72 13 [4,1,0,6,8,12,2,9,7,3] [] [] t199961 = true := by
  decide +kernel
def t199960 : CertTree := (.conflictDup 1 4 7 10)
theorem t199960_ok : checkTreeNode 11 72 13 [4,1,12,6,8,0,2,9,7,3] [] [] t199960 = true := by
  decide +kernel
def t199959 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199959_ok : checkTreeNode 11 72 13 [4,1,0,6,8,0,2,9,7,3] [12] [] t199959 = true := by
  decide +kernel
def t199958 : CertTree := (.conflictDup 4 7 7 9)
theorem t199958_ok : checkTreeNode 11 72 13 [4,1,0,6,8,9,2,12,7,3] [] [] t199958 = true := by
  decide +kernel
def t199957 : CertTree := (.conflictDup 1 4 4 7)
theorem t199957_ok : checkTreeNode 11 72 13 [4,1,12,6,8,9,2,0,7,3] [] [] t199957 = true := by
  decide +kernel
def t199956 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t199956_ok : checkTreeNode 11 72 13 [4,1,0,6,8,9,2,0,7,3] [12] [] t199956 = true := by
  decide +kernel
def t199955 : CertTree := (.branch false t216283 [(2,t216284),(4,t216285)])
theorem t199955_ok : checkTreeNode 11 72 13 [4,1,0,6,0,10,2,7,8,3] [] [] t199955 = true := by
  dsimp only [t199955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216283_ok,t216284_ok,t216285_ok]
  decide +kernel
def t199954 : CertTree := (.branch false t216281 [(2,t216282)])
theorem t199954_ok : checkTreeNode 11 72 13 [4,1,0,6,10,12,2,7,8,3] [] [] t199954 = true := by
  dsimp only [t199954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216281_ok,t216282_ok]
  decide +kernel
def t199953 : CertTree := (.conflictDup 2 4 7 10)
theorem t199953_ok : checkTreeNode 11 72 13 [4,1,12,6,10,0,2,7,8,3] [] [] t199953 = true := by
  decide +kernel
def t199952 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199952_ok : checkTreeNode 11 72 13 [4,1,0,6,10,0,2,7,8,3] [12] [] t199952 = true := by
  decide +kernel
def t199951 : CertTree := (.branch false t216278 [(2,t216279),(4,t216280)])
theorem t199951_ok : checkTreeNode 11 72 13 [4,1,0,6,0,7,2,10,8,3] [] [] t199951 = true := by
  dsimp only [t199951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216278_ok,t216279_ok,t216280_ok]
  decide +kernel
def t199950 : CertTree := (.conflictDup 3 6 7 10)
theorem t199950_ok : checkTreeNode 11 72 13 [4,1,0,6,10,7,2,12,8,3] [] [] t199950 = true := by
  decide +kernel
def t199949 : CertTree := (.conflictDup 1 4 4 7)
theorem t199949_ok : checkTreeNode 11 72 13 [4,1,12,6,10,7,2,0,8,3] [] [] t199949 = true := by
  decide +kernel
def t199948 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t199948_ok : checkTreeNode 11 72 13 [4,1,0,6,10,7,2,0,8,3] [12] [] t199948 = true := by
  decide +kernel
def t199947 : CertTree := (.conflictDup 4 6 7 9)
theorem t199947_ok : checkTreeNode 11 72 13 [4,1,0,6,12,7,2,8,11,3] [] [] t199947 = true := by
  decide +kernel
def t199946 : CertTree := (.conflictDup 1 4 7 9)
theorem t199946_ok : checkTreeNode 11 72 13 [4,1,12,6,0,7,2,8,11,3] [] [] t199946 = true := by
  decide +kernel
def t199945 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199945_ok : checkTreeNode 11 72 13 [4,1,0,6,0,7,2,8,11,3] [12] [] t199945 = true := by
  decide +kernel
def t172832 : CertTree := (.branch false t199975 [(2,t199976),(5,t199977)])
theorem t172832_ok : checkTreeNode 11 72 12 [4,1,0,8,6,0,2,9,7,3] [] [] t172832 = true := by
  dsimp only [t172832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199975_ok,t199976_ok,t199977_ok]
  decide +kernel
def t172831 : CertTree := (.branch false t199972 [(2,t199973),(7,t199974)])
theorem t172831_ok : checkTreeNode 11 72 12 [4,1,0,8,6,9,2,0,7,3] [] [] t172831 = true := by
  dsimp only [t172831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199972_ok,t199973_ok,t199974_ok]
  decide +kernel
def t172830 : CertTree := (.conflictDup 0 3 6 8)
theorem t172830_ok : checkTreeNode 11 72 12 [4,1,8,0,6,0,2,11,7,3] [] [] t172830 = true := by
  decide +kernel
def t172829 : CertTree := (.conflictDup 0 3 5 7)
theorem t172829_ok : checkTreeNode 11 72 12 [4,1,8,0,6,11,2,0,7,3] [] [] t172829 = true := by
  decide +kernel
def t172828 : CertTree := (.branch false t199969 [(5,t199970),(7,t199971)])
theorem t172828_ok : checkTreeNode 11 72 12 [4,1,8,11,6,0,2,0,7,3] [] [] t172828 = true := by
  dsimp only [t172828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199969_ok,t199970_ok,t199971_ok]
  decide +kernel
def t172827 : CertTree := (.dual 16 [(2,p 0x15290722398a2c520c2904),(1,p 0x1121071e398a24420c2104),(1,p 0x73182108)] [])
theorem t172827_ok : checkTreeNode 11 72 12 [4,1,8,0,6,0,2,0,7,3] [11] [] t172827 = true := by
  decide +kernel
def t172826 : CertTree := (.branch false t199966 [(2,t199967),(5,t199968)])
theorem t172826_ok : checkTreeNode 11 72 12 [4,1,0,10,6,0,2,7,8,3] [] [] t172826 = true := by
  dsimp only [t172826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199966_ok,t199967_ok,t199968_ok]
  decide +kernel
def t172825 : CertTree := (.conflictDup 4 6 8 10)
theorem t172825_ok : checkTreeNode 11 72 12 [4,1,0,0,6,8,2,7,11,3] [] [] t172825 = true := by
  decide +kernel
def t172824 : CertTree := (.conflictDup 3 5 5 8)
theorem t172824_ok : checkTreeNode 11 72 12 [4,1,0,11,6,8,2,7,0,3] [] [] t172824 = true := by
  decide +kernel
def t172823 : CertTree := (.conflictDup 0 3 4 7)
theorem t172823_ok : checkTreeNode 11 72 12 [4,1,11,0,6,8,2,7,0,3] [] [] t172823 = true := by
  decide +kernel
def t172822 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t172822_ok : checkTreeNode 11 72 12 [4,1,0,0,6,8,2,7,0,3] [11] [] t172822 = true := by
  decide +kernel
def t172821 : CertTree := (.conflictDup 5 7 8 10)
theorem t172821_ok : checkTreeNode 11 72 12 [4,1,0,8,6,11,2,7,10,3] [] [] t172821 = true := by
  decide +kernel
def t172820 : CertTree := (.conflictDup 1 4 7 10)
theorem t172820_ok : checkTreeNode 11 72 12 [4,1,11,8,6,0,2,7,10,3] [] [] t172820 = true := by
  decide +kernel
def t172819 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172819_ok : checkTreeNode 11 72 12 [4,1,0,8,6,0,2,7,10,3] [11] [] t172819 = true := by
  decide +kernel
def t172818 : CertTree := (.branch false t199963 [(2,t199964),(7,t199965)])
theorem t172818_ok : checkTreeNode 11 72 12 [4,1,0,10,6,7,2,0,8,3] [] [] t172818 = true := by
  dsimp only [t172818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199963_ok,t199964_ok,t199965_ok]
  decide +kernel
def t172817 : CertTree := (.conflictDup 4 6 7 9)
theorem t172817_ok : checkTreeNode 11 72 12 [4,1,0,7,6,11,2,8,9,3] [] [] t172817 = true := by
  decide +kernel
def t172816 : CertTree := (.conflictDup 1 3 8 10)
theorem t172816_ok : checkTreeNode 11 72 12 [4,1,11,7,6,0,2,8,9,3] [] [] t172816 = true := by
  decide +kernel
def t172815 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172815_ok : checkTreeNode 11 72 12 [4,1,0,7,6,0,2,8,9,3] [11] [] t172815 = true := by
  decide +kernel
def t172814 : CertTree := (.conflictDup 3 7 7 10)
theorem t172814_ok : checkTreeNode 11 72 12 [4,1,0,7,6,8,2,11,9,3] [] [] t172814 = true := by
  decide +kernel
def t172813 : CertTree := (.conflictDup 1 3 8 10)
theorem t172813_ok : checkTreeNode 11 72 12 [4,1,11,7,6,8,2,0,9,3] [] [] t172813 = true := by
  decide +kernel
def t172812 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172812_ok : checkTreeNode 11 72 12 [4,1,0,7,6,8,2,0,9,3] [11] [] t172812 = true := by
  decide +kernel
def t172811 : CertTree := (.advance 0 3 t199962)
theorem t172811_ok : checkTreeNode 11 72 12 [4,1,7,0,6,0,2,9,10,3] [] [] t172811 = true := by
  dsimp only [t172811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199962_ok]
  decide +kernel
def t172810 : CertTree := (.branch false t199959 [(2,t199960),(5,t199961)])
theorem t172810_ok : checkTreeNode 11 72 12 [4,1,0,6,8,0,2,9,7,3] [] [] t172810 = true := by
  dsimp only [t172810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199959_ok,t199960_ok,t199961_ok]
  decide +kernel
def t172809 : CertTree := (.branch false t199956 [(2,t199957),(7,t199958)])
theorem t172809_ok : checkTreeNode 11 72 12 [4,1,0,6,8,9,2,0,7,3] [] [] t172809 = true := by
  dsimp only [t172809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199956_ok,t199957_ok,t199958_ok]
  decide +kernel
def t172808 : CertTree := (.advance 5 7 t199955)
theorem t172808_ok : checkTreeNode 11 72 12 [4,1,0,6,0,10,2,7,8,3] [] [] t172808 = true := by
  dsimp only [t172808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199955_ok]
  decide +kernel
def t172807 : CertTree := (.branch false t199952 [(2,t199953),(5,t199954)])
theorem t172807_ok : checkTreeNode 11 72 12 [4,1,0,6,10,0,2,7,8,3] [] [] t172807 = true := by
  dsimp only [t172807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199952_ok,t199953_ok,t199954_ok]
  decide +kernel
def t172806 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t172806_ok : checkTreeNode 11 72 12 [4,1,0,6,0,8,2,7,11,3] [] [] t172806 = true := by
  decide +kernel
def t172805 : CertTree := (.conflictDup 3 5 5 8)
theorem t172805_ok : checkTreeNode 11 72 12 [4,1,0,6,11,8,2,7,0,3] [] [] t172805 = true := by
  decide +kernel
def t172804 : CertTree := (.conflictDup 2 4 5 8)
theorem t172804_ok : checkTreeNode 11 72 12 [4,1,11,6,0,8,2,7,0,3] [] [] t172804 = true := by
  decide +kernel
def t172803 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t172803_ok : checkTreeNode 11 72 12 [4,1,0,6,0,8,2,7,0,3] [11] [] t172803 = true := by
  decide +kernel
def t172802 : CertTree := (.conflictDup 5 7 8 10)
theorem t172802_ok : checkTreeNode 11 72 12 [4,1,0,6,8,11,2,7,10,3] [] [] t172802 = true := by
  decide +kernel
def t172801 : CertTree := (.conflictDup 2 4 7 9)
theorem t172801_ok : checkTreeNode 11 72 12 [4,1,11,6,8,0,2,7,10,3] [] [] t172801 = true := by
  decide +kernel
def t172800 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172800_ok : checkTreeNode 11 72 12 [4,1,0,6,8,0,2,7,10,3] [11] [] t172800 = true := by
  decide +kernel
def t172799 : CertTree := (.advance 6 8 t199951)
theorem t172799_ok : checkTreeNode 11 72 12 [4,1,0,6,0,7,2,10,8,3] [] [] t172799 = true := by
  dsimp only [t172799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199951_ok]
  decide +kernel
def t172798 : CertTree := (.branch false t199948 [(2,t199949),(7,t199950)])
theorem t172798_ok : checkTreeNode 11 72 12 [4,1,0,6,10,7,2,0,8,3] [] [] t172798 = true := by
  dsimp only [t172798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199948_ok,t199949_ok,t199950_ok]
  decide +kernel
def t172797 : CertTree := (.branch false t199945 [(2,t199946),(4,t199947)])
theorem t172797_ok : checkTreeNode 11 72 12 [4,1,0,6,0,7,2,8,11,3] [] [] t172797 = true := by
  dsimp only [t172797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199945_ok,t199946_ok,t199947_ok]
  decide +kernel
def t172796 : CertTree := (.conflictDup 3 5 5 8)
theorem t172796_ok : checkTreeNode 11 72 12 [4,1,0,6,11,7,2,8,0,3] [] [] t172796 = true := by
  decide +kernel
def t172795 : CertTree := (.conflictDup 2 4 5 8)
theorem t172795_ok : checkTreeNode 11 72 12 [4,1,11,6,0,7,2,8,0,3] [] [] t172795 = true := by
  decide +kernel
def t172794 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t172794_ok : checkTreeNode 11 72 12 [4,1,0,6,0,7,2,8,0,3] [11] [] t172794 = true := by
  decide +kernel
def t172793 : CertTree := (.conflictDup 6 8 8 10)
theorem t172793_ok : checkTreeNode 11 72 12 [4,1,0,6,8,7,2,11,10,3] [] [] t172793 = true := by
  decide +kernel
def t172792 : CertTree := (.conflictDup 2 4 4 7)
theorem t172792_ok : checkTreeNode 11 72 12 [4,1,11,6,8,7,2,0,10,3] [] [] t172792 = true := by
  decide +kernel
def t172791 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172791_ok : checkTreeNode 11 72 12 [4,1,0,6,8,7,2,0,10,3] [11] [] t172791 = true := by
  decide +kernel
def t172790 : CertTree := (.conflictDup 4 7 7 10)
theorem t172790_ok : checkTreeNode 11 72 12 [4,1,0,6,7,11,2,8,9,3] [] [] t172790 = true := by
  decide +kernel
def t172789 : CertTree := (.conflictDup 1 3 8 10)
theorem t172789_ok : checkTreeNode 11 72 12 [4,1,11,6,7,0,2,8,9,3] [] [] t172789 = true := by
  decide +kernel
def t172788 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172788_ok : checkTreeNode 11 72 12 [4,1,0,6,7,0,2,8,9,3] [11] [] t172788 = true := by
  decide +kernel
def t172787 : CertTree := (.conflictDup 3 7 7 10)
theorem t172787_ok : checkTreeNode 11 72 12 [4,1,0,6,7,8,2,11,9,3] [] [] t172787 = true := by
  decide +kernel
def t172786 : CertTree := (.conflictDup 1 3 8 10)
theorem t172786_ok : checkTreeNode 11 72 12 [4,1,11,6,7,8,2,0,9,3] [] [] t172786 = true := by
  decide +kernel
def t172785 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172785_ok : checkTreeNode 11 72 12 [4,1,0,6,7,8,2,0,9,3] [11] [] t172785 = true := by
  decide +kernel
def t137807 : CertTree := (.advance 6 8 t172832)
theorem t137807_ok : checkTreeNode 11 72 11 [4,1,0,8,6,0,2,9,7,3] [] [] t137807 = true := by
  dsimp only [t137807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172832_ok]
  decide +kernel
def t137806 : CertTree := (.advance 5 7 t172831)
theorem t137806_ok : checkTreeNode 11 72 11 [4,1,0,8,6,9,2,0,7,3] [] [] t137806 = true := by
  dsimp only [t137806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172831_ok]
  decide +kernel
def t137805 : CertTree := (.branch false t172827 [(3,t172828),(5,t172829),(7,t172830)])
theorem t137805_ok : checkTreeNode 11 72 11 [4,1,8,0,6,0,2,0,7,3] [] [] t137805 = true := by
  dsimp only [t137805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172827_ok,t172828_ok,t172829_ok,t172830_ok]
  decide +kernel
def t137804 : CertTree := (.conflictDup 4 7 7 10)
theorem t137804_ok : checkTreeNode 11 72 11 [4,1,0,0,6,10,2,7,8,3] [] [] t137804 = true := by
  decide +kernel
def t137803 : CertTree := (.advance 8 10 t172826)
theorem t137803_ok : checkTreeNode 11 72 11 [4,1,0,10,6,0,2,7,8,3] [] [] t137803 = true := by
  dsimp only [t137803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172826_ok]
  decide +kernel
def t137802 : CertTree := (.conflictDup 1 3 8 10)
theorem t137802_ok : checkTreeNode 11 72 11 [4,1,10,0,6,0,2,7,8,3] [] [] t137802 = true := by
  decide +kernel
def t137801 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t137801_ok : checkTreeNode 11 72 11 [4,1,0,0,6,0,2,7,8,3] [10] [] t137801 = true := by
  decide +kernel
def t137800 : CertTree := (.branch false t172822 [(2,t172823),(3,t172824),(8,t172825)])
theorem t137800_ok : checkTreeNode 11 72 11 [4,1,0,0,6,8,2,7,0,3] [] [] t137800 = true := by
  dsimp only [t137800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172822_ok,t172823_ok,t172824_ok,t172825_ok]
  decide +kernel
def t137799 : CertTree := (.branch false t172819 [(2,t172820),(5,t172821)])
theorem t137799_ok : checkTreeNode 11 72 11 [4,1,0,8,6,0,2,7,10,3] [] [] t137799 = true := by
  dsimp only [t137799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172819_ok,t172820_ok,t172821_ok]
  decide +kernel
def t137798 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t137798_ok : checkTreeNode 11 72 11 [4,1,0,8,6,10,2,7,0,3] [] [] t137798 = true := by
  decide +kernel
def t137797 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t137797_ok : checkTreeNode 11 72 11 [4,1,10,8,6,0,2,7,0,3] [] [] t137797 = true := by
  decide +kernel
def t137796 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t137796_ok : checkTreeNode 11 72 11 [4,1,0,8,6,0,2,7,0,3] [10] [] t137796 = true := by
  decide +kernel
def t137795 : CertTree := (.dual 9 [(3,p 0xb1c318818c2)] [])
theorem t137795_ok : checkTreeNode 11 72 11 [4,1,0,0,6,7,2,10,8,3] [] [] t137795 = true := by
  decide +kernel
def t137794 : CertTree := (.advance 8 10 t172818)
theorem t137794_ok : checkTreeNode 11 72 11 [4,1,0,10,6,7,2,0,8,3] [] [] t137794 = true := by
  dsimp only [t137794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172818_ok]
  decide +kernel
def t137793 : CertTree := (.conflictDup 1 3 8 10)
theorem t137793_ok : checkTreeNode 11 72 11 [4,1,10,0,6,7,2,0,8,3] [] [] t137793 = true := by
  decide +kernel
def t137792 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t137792_ok : checkTreeNode 11 72 11 [4,1,0,0,6,7,2,0,8,3] [10] [] t137792 = true := by
  decide +kernel
def t137791 : CertTree := (.conflictDup 4 6 8 10)
theorem t137791_ok : checkTreeNode 11 72 11 [4,1,0,8,6,7,2,0,10,3] [] [] t137791 = true := by
  decide +kernel
def t137790 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t137790_ok : checkTreeNode 11 72 11 [4,1,0,8,6,7,2,10,0,3] [] [] t137790 = true := by
  decide +kernel
def t137789 : CertTree := (.conflictDup 0 3 4 7)
theorem t137789_ok : checkTreeNode 11 72 11 [4,1,10,8,6,7,2,0,0,3] [] [] t137789 = true := by
  decide +kernel
def t137788 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t137788_ok : checkTreeNode 11 72 11 [4,1,0,8,6,7,2,0,0,3] [10] [] t137788 = true := by
  decide +kernel
def t137787 : CertTree := (.branch false t172815 [(2,t172816),(5,t172817)])
theorem t137787_ok : checkTreeNode 11 72 11 [4,1,0,7,6,0,2,8,9,3] [] [] t137787 = true := by
  dsimp only [t137787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172815_ok,t172816_ok,t172817_ok]
  decide +kernel
def t137786 : CertTree := (.branch false t172812 [(2,t172813),(7,t172814)])
theorem t137786_ok : checkTreeNode 11 72 11 [4,1,0,7,6,8,2,0,9,3] [] [] t137786 = true := by
  dsimp only [t137786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172812_ok,t172813_ok,t172814_ok]
  decide +kernel
def t137785 : CertTree := (.advance 6 8 t172811)
theorem t137785_ok : checkTreeNode 11 72 11 [4,1,7,0,6,0,2,9,10,3] [] [] t137785 = true := by
  dsimp only [t137785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172811_ok]
  decide +kernel
def t137784 : CertTree := (.conflictDup 0 3 5 7)
theorem t137784_ok : checkTreeNode 11 72 11 [4,1,7,0,6,10,2,9,0,3] [] [] t137784 = true := by
  decide +kernel
def t137783 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t137783_ok : checkTreeNode 11 72 11 [4,1,7,10,6,0,2,9,0,3] [] [] t137783 = true := by
  decide +kernel
def t137782 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t137782_ok : checkTreeNode 11 72 11 [4,1,7,0,6,0,2,9,0,3] [10] [] t137782 = true := by
  decide +kernel
def t137781 : CertTree := (.advance 6 8 t172810)
theorem t137781_ok : checkTreeNode 11 72 11 [4,1,0,6,8,0,2,9,7,3] [] [] t137781 = true := by
  dsimp only [t137781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172810_ok]
  decide +kernel
def t137780 : CertTree := (.advance 5 7 t172809)
theorem t137780_ok : checkTreeNode 11 72 11 [4,1,0,6,8,9,2,0,7,3] [] [] t137780 = true := by
  dsimp only [t137780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172809_ok]
  decide +kernel
def t137779 : CertTree := (.advance 8 10 t172808)
theorem t137779_ok : checkTreeNode 11 72 11 [4,1,0,6,0,10,2,7,8,3] [] [] t137779 = true := by
  dsimp only [t137779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172808_ok]
  decide +kernel
def t137778 : CertTree := (.advance 8 10 t172807)
theorem t137778_ok : checkTreeNode 11 72 11 [4,1,0,6,10,0,2,7,8,3] [] [] t137778 = true := by
  dsimp only [t137778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172807_ok]
  decide +kernel
def t137777 : CertTree := (.conflictDup 1 3 8 10)
theorem t137777_ok : checkTreeNode 11 72 11 [4,1,10,6,0,0,2,7,8,3] [] [] t137777 = true := by
  decide +kernel
def t137776 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137776_ok : checkTreeNode 11 72 11 [4,1,0,6,0,0,2,7,8,3] [10] [] t137776 = true := by
  decide +kernel
def t137775 : CertTree := (.branch false t172803 [(2,t172804),(4,t172805),(8,t172806)])
theorem t137775_ok : checkTreeNode 11 72 11 [4,1,0,6,0,8,2,7,0,3] [] [] t137775 = true := by
  dsimp only [t137775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172803_ok,t172804_ok,t172805_ok,t172806_ok]
  decide +kernel
def t137774 : CertTree := (.branch false t172800 [(2,t172801),(5,t172802)])
theorem t137774_ok : checkTreeNode 11 72 11 [4,1,0,6,8,0,2,7,10,3] [] [] t137774 = true := by
  dsimp only [t137774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172800_ok,t172801_ok,t172802_ok]
  decide +kernel
def t137773 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t137773_ok : checkTreeNode 11 72 11 [4,1,0,6,8,10,2,7,0,3] [] [] t137773 = true := by
  decide +kernel
def t137772 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t137772_ok : checkTreeNode 11 72 11 [4,1,10,6,8,0,2,7,0,3] [] [] t137772 = true := by
  decide +kernel
def t137771 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t137771_ok : checkTreeNode 11 72 11 [4,1,0,6,8,0,2,7,0,3] [10] [] t137771 = true := by
  decide +kernel
def t137770 : CertTree := (.advance 8 10 t172799)
theorem t137770_ok : checkTreeNode 11 72 11 [4,1,0,6,0,7,2,10,8,3] [] [] t137770 = true := by
  dsimp only [t137770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172799_ok]
  decide +kernel
def t137769 : CertTree := (.advance 8 10 t172798)
theorem t137769_ok : checkTreeNode 11 72 11 [4,1,0,6,10,7,2,0,8,3] [] [] t137769 = true := by
  dsimp only [t137769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172798_ok]
  decide +kernel
def t137768 : CertTree := (.conflictDup 1 3 8 10)
theorem t137768_ok : checkTreeNode 11 72 11 [4,1,10,6,0,7,2,0,8,3] [] [] t137768 = true := by
  decide +kernel
def t137767 : CertTree := (.dual 9999 [(1333,p 0x2a520e21061e314824418820c2),(667,p 0x8420294a1c318818c2)] [])
theorem t137767_ok : checkTreeNode 11 72 11 [4,1,0,6,0,7,2,0,8,3] [10] [] t137767 = true := by
  decide +kernel
def t137766 : CertTree := (.branch false t172794 [(2,t172795),(4,t172796),(8,t172797)])
theorem t137766_ok : checkTreeNode 11 72 11 [4,1,0,6,0,7,2,8,0,3] [] [] t137766 = true := by
  dsimp only [t137766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172794_ok,t172795_ok,t172796_ok,t172797_ok]
  decide +kernel
def t137765 : CertTree := (.branch false t172791 [(2,t172792),(7,t172793)])
theorem t137765_ok : checkTreeNode 11 72 11 [4,1,0,6,8,7,2,0,10,3] [] [] t137765 = true := by
  dsimp only [t137765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172791_ok,t172792_ok,t172793_ok]
  decide +kernel
def t137764 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t137764_ok : checkTreeNode 11 72 11 [4,1,0,6,8,7,2,10,0,3] [] [] t137764 = true := by
  decide +kernel
def t137763 : CertTree := (.conflictDup 1 4 4 7)
theorem t137763_ok : checkTreeNode 11 72 11 [4,1,10,6,8,7,2,0,0,3] [] [] t137763 = true := by
  decide +kernel
def t137762 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t137762_ok : checkTreeNode 11 72 11 [4,1,0,6,8,7,2,0,0,3] [10] [] t137762 = true := by
  decide +kernel
def t137761 : CertTree := (.branch false t172788 [(2,t172789),(5,t172790)])
theorem t137761_ok : checkTreeNode 11 72 11 [4,1,0,6,7,0,2,8,9,3] [] [] t137761 = true := by
  dsimp only [t137761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172788_ok,t172789_ok,t172790_ok]
  decide +kernel
def t137760 : CertTree := (.branch false t172785 [(2,t172786),(7,t172787)])
theorem t137760_ok : checkTreeNode 11 72 11 [4,1,0,6,7,8,2,0,9,3] [] [] t137760 = true := by
  dsimp only [t137760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172785_ok,t172786_ok,t172787_ok]
  decide +kernel
def t98983 : CertTree := (.advance 8 10 t137807)
theorem t98983_ok : checkTreeNode 11 72 10 [4,1,0,8,6,0,2,9,7,3] [] [] t98983 = true := by
  dsimp only [t98983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137807_ok]
  decide +kernel
def t98982 : CertTree := (.advance 8 10 t137806)
theorem t98982_ok : checkTreeNode 11 72 10 [4,1,0,8,6,9,2,0,7,3] [] [] t98982 = true := by
  dsimp only [t98982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137806_ok]
  decide +kernel
def t98981 : CertTree := (.conflictDup 1 3 8 10)
theorem t98981_ok : checkTreeNode 11 72 10 [4,1,9,8,6,0,2,0,7,3] [] [] t98981 = true := by
  decide +kernel
def t98980 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t98980_ok : checkTreeNode 11 72 10 [4,1,0,8,6,0,2,0,7,3] [9] [] t98980 = true := by
  decide +kernel
def t98979 : CertTree := (.advance 8 10 t137805)
theorem t98979_ok : checkTreeNode 11 72 10 [4,1,8,0,6,0,2,0,7,3] [] [] t98979 = true := by
  dsimp only [t98979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137805_ok]
  decide +kernel
def t98978 : CertTree := (.branch false t137801 [(2,t137802),(3,t137803),(5,t137804)])
theorem t98978_ok : checkTreeNode 11 72 10 [4,1,0,0,6,0,2,7,8,3] [] [] t98978 = true := by
  dsimp only [t98978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137801_ok,t137802_ok,t137803_ok,t137804_ok]
  decide +kernel
def t98977 : CertTree := (.advance 5 7 t137800)
theorem t98977_ok : checkTreeNode 11 72 10 [4,1,0,0,6,8,2,7,0,3] [] [] t98977 = true := by
  dsimp only [t98977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137800_ok]
  decide +kernel
def t98976 : CertTree := (.branch false t137796 [(2,t137797),(5,t137798),(8,t137799)])
theorem t98976_ok : checkTreeNode 11 72 10 [4,1,0,8,6,0,2,7,0,3] [] [] t98976 = true := by
  dsimp only [t98976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137796_ok,t137797_ok,t137798_ok,t137799_ok]
  decide +kernel
def t98975 : CertTree := (.branch false t137792 [(2,t137793),(3,t137794),(7,t137795)])
theorem t98975_ok : checkTreeNode 11 72 10 [4,1,0,0,6,7,2,0,8,3] [] [] t98975 = true := by
  dsimp only [t98975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137792_ok,t137793_ok,t137794_ok,t137795_ok]
  decide +kernel
def t98974 : CertTree := (.branch false t137788 [(2,t137789),(7,t137790),(8,t137791)])
theorem t98974_ok : checkTreeNode 11 72 10 [4,1,0,8,6,7,2,0,0,3] [] [] t98974 = true := by
  dsimp only [t98974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137788_ok,t137789_ok,t137790_ok,t137791_ok]
  decide +kernel
def t98973 : CertTree := (.conflictDup 6 8 8 10)
theorem t98973_ok : checkTreeNode 11 72 10 [4,1,0,7,6,0,2,9,8,3] [] [] t98973 = true := by
  decide +kernel
def t98972 : CertTree := (.conflictDup 5 7 8 10)
theorem t98972_ok : checkTreeNode 11 72 10 [4,1,0,7,6,9,2,0,8,3] [] [] t98972 = true := by
  decide +kernel
def t98971 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t98971_ok : checkTreeNode 11 72 10 [4,1,9,7,6,0,2,0,8,3] [] [] t98971 = true := by
  decide +kernel
def t98970 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t98970_ok : checkTreeNode 11 72 10 [4,1,0,7,6,0,2,0,8,3] [9] [] t98970 = true := by
  decide +kernel
def t98969 : CertTree := (.advance 6 8 t137787)
theorem t98969_ok : checkTreeNode 11 72 10 [4,1,0,7,6,0,2,8,9,3] [] [] t98969 = true := by
  dsimp only [t98969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137787_ok]
  decide +kernel
def t98968 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t98968_ok : checkTreeNode 11 72 10 [4,1,0,7,6,9,2,8,0,3] [] [] t98968 = true := by
  decide +kernel
def t98967 : CertTree := (.conflictDup 1 3 6 8)
theorem t98967_ok : checkTreeNode 11 72 10 [4,1,9,7,6,0,2,8,0,3] [] [] t98967 = true := by
  decide +kernel
def t98966 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t98966_ok : checkTreeNode 11 72 10 [4,1,0,7,6,0,2,8,0,3] [9] [] t98966 = true := by
  decide +kernel
def t98965 : CertTree := (.advance 5 7 t137786)
theorem t98965_ok : checkTreeNode 11 72 10 [4,1,0,7,6,8,2,0,9,3] [] [] t98965 = true := by
  dsimp only [t98965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137786_ok]
  decide +kernel
def t98964 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t98964_ok : checkTreeNode 11 72 10 [4,1,0,7,6,8,2,9,0,3] [] [] t98964 = true := by
  decide +kernel
def t98963 : CertTree := (.conflictDup 1 3 5 7)
theorem t98963_ok : checkTreeNode 11 72 10 [4,1,9,7,6,8,2,0,0,3] [] [] t98963 = true := by
  decide +kernel
def t98962 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t98962_ok : checkTreeNode 11 72 10 [4,1,0,7,6,8,2,0,0,3] [9] [] t98962 = true := by
  decide +kernel
def t98961 : CertTree := (.conflictDup 0 3 8 10)
theorem t98961_ok : checkTreeNode 11 72 10 [4,1,7,0,6,0,2,0,9,3] [] [] t98961 = true := by
  decide +kernel
def t98960 : CertTree := (.branch false t137782 [(3,t137783),(5,t137784),(8,t137785)])
theorem t98960_ok : checkTreeNode 11 72 10 [4,1,7,0,6,0,2,9,0,3] [] [] t98960 = true := by
  dsimp only [t98960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137782_ok,t137783_ok,t137784_ok,t137785_ok]
  decide +kernel
def t98959 : CertTree := (.dual 8 [(1,p 0x1544841c58841842082102),(3,p 0x1544841c2108)] [])
theorem t98959_ok : checkTreeNode 11 72 10 [4,1,7,0,6,9,2,0,0,3] [] [] t98959 = true := by
  decide +kernel
def t98958 : CertTree := (.dual 16 [(2,p 0xaaa520e4473143188),(1,p 0x55121071e398a)] [])
theorem t98958_ok : checkTreeNode 11 72 10 [4,1,7,9,6,0,2,0,0,3] [] [] t98958 = true := by
  decide +kernel
def t98957 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t98957_ok : checkTreeNode 11 72 10 [4,1,7,0,6,0,2,0,0,3] [9] [] t98957 = true := by
  decide +kernel
def t98956 : CertTree := (.advance 8 10 t137781)
theorem t98956_ok : checkTreeNode 11 72 10 [4,1,0,6,8,0,2,9,7,3] [] [] t98956 = true := by
  dsimp only [t98956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137781_ok]
  decide +kernel
def t98955 : CertTree := (.advance 8 10 t137780)
theorem t98955_ok : checkTreeNode 11 72 10 [4,1,0,6,8,9,2,0,7,3] [] [] t98955 = true := by
  dsimp only [t98955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137780_ok]
  decide +kernel
def t98954 : CertTree := (.conflictDup 1 3 8 10)
theorem t98954_ok : checkTreeNode 11 72 10 [4,1,9,6,8,0,2,0,7,3] [] [] t98954 = true := by
  decide +kernel
def t98953 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t98953_ok : checkTreeNode 11 72 10 [4,1,0,6,8,0,2,0,7,3] [9] [] t98953 = true := by
  decide +kernel
def t98952 : CertTree := (.branch false t137776 [(2,t137777),(4,t137778),(5,t137779)])
theorem t98952_ok : checkTreeNode 11 72 10 [4,1,0,6,0,0,2,7,8,3] [] [] t98952 = true := by
  dsimp only [t98952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137776_ok,t137777_ok,t137778_ok,t137779_ok]
  decide +kernel
def t98951 : CertTree := (.advance 5 7 t137775)
theorem t98951_ok : checkTreeNode 11 72 10 [4,1,0,6,0,8,2,7,0,3] [] [] t98951 = true := by
  dsimp only [t98951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137775_ok]
  decide +kernel
def t98950 : CertTree := (.branch false t137771 [(2,t137772),(5,t137773),(8,t137774)])
theorem t98950_ok : checkTreeNode 11 72 10 [4,1,0,6,8,0,2,7,0,3] [] [] t98950 = true := by
  dsimp only [t98950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137771_ok,t137772_ok,t137773_ok,t137774_ok]
  decide +kernel
def t98949 : CertTree := (.branch false t137767 [(2,t137768),(4,t137769),(7,t137770)])
theorem t98949_ok : checkTreeNode 11 72 10 [4,1,0,6,0,7,2,0,8,3] [] [] t98949 = true := by
  dsimp only [t98949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137767_ok,t137768_ok,t137769_ok,t137770_ok]
  decide +kernel
def t98948 : CertTree := (.advance 6 8 t137766)
theorem t98948_ok : checkTreeNode 11 72 10 [4,1,0,6,0,7,2,8,0,3] [] [] t98948 = true := by
  dsimp only [t98948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137766_ok]
  decide +kernel
def t98947 : CertTree := (.branch false t137762 [(2,t137763),(7,t137764),(8,t137765)])
theorem t98947_ok : checkTreeNode 11 72 10 [4,1,0,6,8,7,2,0,0,3] [] [] t98947 = true := by
  dsimp only [t98947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137762_ok,t137763_ok,t137764_ok,t137765_ok]
  decide +kernel
def t98946 : CertTree := (.conflictDup 6 8 8 10)
theorem t98946_ok : checkTreeNode 11 72 10 [4,1,0,6,7,0,2,9,8,3] [] [] t98946 = true := by
  decide +kernel
def t98945 : CertTree := (.conflictDup 5 7 8 10)
theorem t98945_ok : checkTreeNode 11 72 10 [4,1,0,6,7,9,2,0,8,3] [] [] t98945 = true := by
  decide +kernel
def t98944 : CertTree := (.dual 16 [(2,p 0x2a520e4473143188),(1,p 0x1121071e398a)] [])
theorem t98944_ok : checkTreeNode 11 72 10 [4,1,9,6,7,0,2,0,8,3] [] [] t98944 = true := by
  decide +kernel
def t98943 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t98943_ok : checkTreeNode 11 72 10 [4,1,0,6,7,0,2,0,8,3] [9] [] t98943 = true := by
  decide +kernel
def t98942 : CertTree := (.advance 6 8 t137761)
theorem t98942_ok : checkTreeNode 11 72 10 [4,1,0,6,7,0,2,8,9,3] [] [] t98942 = true := by
  dsimp only [t98942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137761_ok]
  decide +kernel
def t98941 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t98941_ok : checkTreeNode 11 72 10 [4,1,0,6,7,9,2,8,0,3] [] [] t98941 = true := by
  decide +kernel
def t98940 : CertTree := (.conflictDup 1 3 6 8)
theorem t98940_ok : checkTreeNode 11 72 10 [4,1,9,6,7,0,2,8,0,3] [] [] t98940 = true := by
  decide +kernel
def t98939 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t98939_ok : checkTreeNode 11 72 10 [4,1,0,6,7,0,2,8,0,3] [9] [] t98939 = true := by
  decide +kernel
def t98938 : CertTree := (.advance 5 7 t137760)
theorem t98938_ok : checkTreeNode 11 72 10 [4,1,0,6,7,8,2,0,9,3] [] [] t98938 = true := by
  dsimp only [t98938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137760_ok]
  decide +kernel
def t98937 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t98937_ok : checkTreeNode 11 72 10 [4,1,0,6,7,8,2,9,0,3] [] [] t98937 = true := by
  decide +kernel
def t98936 : CertTree := (.conflictDup 1 3 5 7)
theorem t98936_ok : checkTreeNode 11 72 10 [4,1,9,6,7,8,2,0,0,3] [] [] t98936 = true := by
  decide +kernel
def t98935 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t98935_ok : checkTreeNode 11 72 10 [4,1,0,6,7,8,2,0,0,3] [9] [] t98935 = true := by
  decide +kernel
def t60912 : CertTree := (.conflictDup 6 8 8 10)
theorem t60912_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,2,8,7,3] [] [] t60912 = true := by
  decide +kernel
def t60911 : CertTree := (.conflictDup 5 7 8 10)
theorem t60911_ok : checkTreeNode 11 72 9 [4,1,0,0,6,8,2,0,7,3] [] [] t60911 = true := by
  decide +kernel
def t60910 : CertTree := (.branch false t98980 [(2,t98981),(5,t98982),(7,t98983)])
theorem t60910_ok : checkTreeNode 11 72 9 [4,1,0,8,6,0,2,0,7,3] [] [] t60910 = true := by
  dsimp only [t60910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98980_ok,t98981_ok,t98982_ok,t98983_ok]
  decide +kernel
def t60909 : CertTree := (.advance 1 3 t98979)
theorem t60909_ok : checkTreeNode 11 72 9 [4,1,8,0,6,0,2,0,7,3] [] [] t60909 = true := by
  dsimp only [t60909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98979_ok]
  decide +kernel
def t60908 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60908_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,2,0,7,3] [8] [] t60908 = true := by
  decide +kernel
def t60907 : CertTree := (.advance 6 8 t98978)
theorem t60907_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,2,7,8,3] [] [] t60907 = true := by
  dsimp only [t60907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98978_ok]
  decide +kernel
def t60906 : CertTree := (.advance 6 8 t98977)
theorem t60906_ok : checkTreeNode 11 72 9 [4,1,0,0,6,8,2,7,0,3] [] [] t60906 = true := by
  dsimp only [t60906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98977_ok]
  decide +kernel
def t60905 : CertTree := (.advance 6 8 t98976)
theorem t60905_ok : checkTreeNode 11 72 9 [4,1,0,8,6,0,2,7,0,3] [] [] t60905 = true := by
  dsimp only [t60905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98976_ok]
  decide +kernel
def t60904 : CertTree := (.conflictDup 1 3 6 8)
theorem t60904_ok : checkTreeNode 11 72 9 [4,1,8,0,6,0,2,7,0,3] [] [] t60904 = true := by
  decide +kernel
def t60903 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t60903_ok : checkTreeNode 11 72 9 [4,1,0,0,6,0,2,7,0,3] [8] [] t60903 = true := by
  decide +kernel
def t60902 : CertTree := (.advance 5 7 t98975)
theorem t60902_ok : checkTreeNode 11 72 9 [4,1,0,0,6,7,2,0,8,3] [] [] t60902 = true := by
  dsimp only [t60902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98975_ok]
  decide +kernel
def t60901 : CertTree := (.dual 8 [(1,p 0x15292814938f24418818c2),(1,p 0x14948b1c318818c2)] [])
theorem t60901_ok : checkTreeNode 11 72 9 [4,1,0,0,6,7,2,8,0,3] [] [] t60901 = true := by
  decide +kernel
def t60900 : CertTree := (.advance 5 7 t98974)
theorem t60900_ok : checkTreeNode 11 72 9 [4,1,0,8,6,7,2,0,0,3] [] [] t60900 = true := by
  dsimp only [t60900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98974_ok]
  decide +kernel
def t60899 : CertTree := (.conflictDup 1 3 5 7)
theorem t60899_ok : checkTreeNode 11 72 9 [4,1,8,0,6,7,2,0,0,3] [] [] t60899 = true := by
  decide +kernel
def t60898 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t60898_ok : checkTreeNode 11 72 9 [4,1,0,0,6,7,2,0,0,3] [8] [] t60898 = true := by
  decide +kernel
def t60897 : CertTree := (.branch false t98970 [(2,t98971),(5,t98972),(7,t98973)])
theorem t60897_ok : checkTreeNode 11 72 9 [4,1,0,7,6,0,2,0,8,3] [] [] t60897 = true := by
  dsimp only [t60897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98970_ok,t98971_ok,t98972_ok,t98973_ok]
  decide +kernel
def t60896 : CertTree := (.branch false t98966 [(2,t98967),(5,t98968),(8,t98969)])
theorem t60896_ok : checkTreeNode 11 72 9 [4,1,0,7,6,0,2,8,0,3] [] [] t60896 = true := by
  dsimp only [t60896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98966_ok,t98967_ok,t98968_ok,t98969_ok]
  decide +kernel
def t60895 : CertTree := (.branch false t98962 [(2,t98963),(7,t98964),(8,t98965)])
theorem t60895_ok : checkTreeNode 11 72 9 [4,1,0,7,6,8,2,0,0,3] [] [] t60895 = true := by
  dsimp only [t60895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98962_ok,t98963_ok,t98964_ok,t98965_ok]
  decide +kernel
def t60894 : CertTree := (.conflictDup 0 3 3 5)
theorem t60894_ok : checkTreeNode 11 72 9 [4,1,8,7,6,0,2,0,0,3] [] [] t60894 = true := by
  decide +kernel
def t60893 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t60893_ok : checkTreeNode 11 72 9 [4,1,0,7,6,0,2,0,0,3] [8] [] t60893 = true := by
  decide +kernel
def t60892 : CertTree := (.branch false t98957 [(3,t98958),(5,t98959),(7,t98960),(8,t98961)])
theorem t60892_ok : checkTreeNode 11 72 9 [4,1,7,0,6,0,2,0,0,3] [] [] t60892 = true := by
  dsimp only [t60892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98957_ok,t98958_ok,t98959_ok,t98960_ok,t98961_ok]
  decide +kernel
def t60891 : CertTree := (.conflictDup 6 8 8 10)
theorem t60891_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,2,8,7,3] [] [] t60891 = true := by
  decide +kernel
def t60890 : CertTree := (.conflictDup 5 7 8 10)
theorem t60890_ok : checkTreeNode 11 72 9 [4,1,0,6,0,8,2,0,7,3] [] [] t60890 = true := by
  decide +kernel
def t60889 : CertTree := (.branch false t98953 [(2,t98954),(5,t98955),(7,t98956)])
theorem t60889_ok : checkTreeNode 11 72 9 [4,1,0,6,8,0,2,0,7,3] [] [] t60889 = true := by
  dsimp only [t60889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98953_ok,t98954_ok,t98955_ok,t98956_ok]
  decide +kernel
def t60888 : CertTree := (.dual 2 [(1,p 0x1121071e294a),(1,p 0x294a)] [])
theorem t60888_ok : checkTreeNode 11 72 9 [4,1,8,6,0,0,2,0,7,3] [] [] t60888 = true := by
  decide +kernel
def t60887 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t60887_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,2,0,7,3] [8] [] t60887 = true := by
  decide +kernel
def t60886 : CertTree := (.advance 6 8 t98952)
theorem t60886_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,2,7,8,3] [] [] t60886 = true := by
  dsimp only [t60886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98952_ok]
  decide +kernel
def t60885 : CertTree := (.advance 6 8 t98951)
theorem t60885_ok : checkTreeNode 11 72 9 [4,1,0,6,0,8,2,7,0,3] [] [] t60885 = true := by
  dsimp only [t60885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98951_ok]
  decide +kernel
def t60884 : CertTree := (.advance 6 8 t98950)
theorem t60884_ok : checkTreeNode 11 72 9 [4,1,0,6,8,0,2,7,0,3] [] [] t60884 = true := by
  dsimp only [t60884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98950_ok]
  decide +kernel
def t60883 : CertTree := (.conflictDup 1 3 6 8)
theorem t60883_ok : checkTreeNode 11 72 9 [4,1,8,6,0,0,2,7,0,3] [] [] t60883 = true := by
  decide +kernel
def t60882 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t60882_ok : checkTreeNode 11 72 9 [4,1,0,6,0,0,2,7,0,3] [8] [] t60882 = true := by
  decide +kernel
def t60881 : CertTree := (.advance 5 7 t98949)
theorem t60881_ok : checkTreeNode 11 72 9 [4,1,0,6,0,7,2,0,8,3] [] [] t60881 = true := by
  dsimp only [t60881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98949_ok]
  decide +kernel
def t60880 : CertTree := (.advance 5 7 t98948)
theorem t60880_ok : checkTreeNode 11 72 9 [4,1,0,6,0,7,2,8,0,3] [] [] t60880 = true := by
  dsimp only [t60880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98948_ok]
  decide +kernel
def t60879 : CertTree := (.advance 5 7 t98947)
theorem t60879_ok : checkTreeNode 11 72 9 [4,1,0,6,8,7,2,0,0,3] [] [] t60879 = true := by
  dsimp only [t60879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98947_ok]
  decide +kernel
def t60878 : CertTree := (.conflictDup 1 3 5 7)
theorem t60878_ok : checkTreeNode 11 72 9 [4,1,8,6,0,7,2,0,0,3] [] [] t60878 = true := by
  decide +kernel
def t60877 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t60877_ok : checkTreeNode 11 72 9 [4,1,0,6,0,7,2,0,0,3] [8] [] t60877 = true := by
  decide +kernel
def t60876 : CertTree := (.branch false t98943 [(2,t98944),(5,t98945),(7,t98946)])
theorem t60876_ok : checkTreeNode 11 72 9 [4,1,0,6,7,0,2,0,8,3] [] [] t60876 = true := by
  dsimp only [t60876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98943_ok,t98944_ok,t98945_ok,t98946_ok]
  decide +kernel
def t60875 : CertTree := (.branch false t98939 [(2,t98940),(5,t98941),(8,t98942)])
theorem t60875_ok : checkTreeNode 11 72 9 [4,1,0,6,7,0,2,8,0,3] [] [] t60875 = true := by
  dsimp only [t60875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98939_ok,t98940_ok,t98941_ok,t98942_ok]
  decide +kernel
def t60874 : CertTree := (.branch false t98935 [(2,t98936),(7,t98937),(8,t98938)])
theorem t60874_ok : checkTreeNode 11 72 9 [4,1,0,6,7,8,2,0,0,3] [] [] t60874 = true := by
  dsimp only [t60874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98935_ok,t98936_ok,t98937_ok,t98938_ok]
  decide +kernel
def t60873 : CertTree := (.conflictDup 0 3 3 5)
theorem t60873_ok : checkTreeNode 11 72 9 [4,1,8,6,7,0,2,0,0,3] [] [] t60873 = true := by
  decide +kernel
def t60872 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t60872_ok : checkTreeNode 11 72 9 [4,1,0,6,7,0,2,0,0,3] [8] [] t60872 = true := by
  decide +kernel
def t31088 : CertTree := (.branch false t60908 [(2,t60909),(3,t60910),(5,t60911),(7,t60912)])
theorem t31088_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,2,0,7,3] [] [] t31088 = true := by
  dsimp only [t31088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60908_ok,t60909_ok,t60910_ok,t60911_ok,t60912_ok]
  decide +kernel
def t31087 : CertTree := (.branch false t60903 [(2,t60904),(3,t60905),(5,t60906),(8,t60907)])
theorem t31087_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,2,7,0,3] [] [] t31087 = true := by
  dsimp only [t31087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60903_ok,t60904_ok,t60905_ok,t60906_ok,t60907_ok]
  decide +kernel
def t31086 : CertTree := (.branch false t60898 [(2,t60899),(3,t60900),(7,t60901),(8,t60902)])
theorem t31086_ok : checkTreeNode 11 72 8 [4,1,0,0,6,7,2,0,0,3] [] [] t31086 = true := by
  dsimp only [t31086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60898_ok,t60899_ok,t60900_ok,t60901_ok,t60902_ok]
  decide +kernel
def t31085 : CertTree := (.branch false t60893 [(2,t60894),(5,t60895),(7,t60896),(8,t60897)])
theorem t31085_ok : checkTreeNode 11 72 8 [4,1,0,7,6,0,2,0,0,3] [] [] t31085 = true := by
  dsimp only [t31085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60893_ok,t60894_ok,t60895_ok,t60896_ok,t60897_ok]
  decide +kernel
def t31084 : CertTree := (.advance 1 3 t60892)
theorem t31084_ok : checkTreeNode 11 72 8 [4,1,7,0,6,0,2,0,0,3] [] [] t31084 = true := by
  dsimp only [t31084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60892_ok]
  decide +kernel
def t31083 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t31083_ok : checkTreeNode 11 72 8 [4,1,0,0,6,0,2,0,0,3] [7] [] t31083 = true := by
  decide +kernel
def t31082 : CertTree := (.branch false t60887 [(2,t60888),(4,t60889),(5,t60890),(7,t60891)])
theorem t31082_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,2,0,7,3] [] [] t31082 = true := by
  dsimp only [t31082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60887_ok,t60888_ok,t60889_ok,t60890_ok,t60891_ok]
  decide +kernel
def t31081 : CertTree := (.branch false t60882 [(2,t60883),(4,t60884),(5,t60885),(8,t60886)])
theorem t31081_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,2,7,0,3] [] [] t31081 = true := by
  dsimp only [t31081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60882_ok,t60883_ok,t60884_ok,t60885_ok,t60886_ok]
  decide +kernel
def t31080 : CertTree := (.branch false t60877 [(2,t60878),(4,t60879),(7,t60880),(8,t60881)])
theorem t31080_ok : checkTreeNode 11 72 8 [4,1,0,6,0,7,2,0,0,3] [] [] t31080 = true := by
  dsimp only [t31080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60877_ok,t60878_ok,t60879_ok,t60880_ok,t60881_ok]
  decide +kernel
def t31079 : CertTree := (.branch false t60872 [(2,t60873),(5,t60874),(7,t60875),(8,t60876)])
theorem t31079_ok : checkTreeNode 11 72 8 [4,1,0,6,7,0,2,0,0,3] [] [] t31079 = true := by
  dsimp only [t31079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60872_ok,t60873_ok,t60874_ok,t60875_ok,t60876_ok]
  decide +kernel
def t31078 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t31078_ok : checkTreeNode 11 72 8 [4,1,7,6,0,0,2,0,0,3] [] [] t31078 = true := by
  decide +kernel
def t31077 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t31077_ok : checkTreeNode 11 72 8 [4,1,0,6,0,0,2,0,0,3] [7] [] t31077 = true := by
  decide +kernel
def t12999 : CertTree := (.branch false t31083 [(2,t31084),(3,t31085),(5,t31086),(7,t31087),(8,t31088)])
theorem t12999_ok : checkTreeNode 11 72 7 [4,1,0,0,6,0,2,0,0,3] [] [] t12999 = true := by
  dsimp only [t12999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31083_ok,t31084_ok,t31085_ok,t31086_ok,t31087_ok,t31088_ok]
  decide +kernel
def t12998 : CertTree := (.branch false t31077 [(2,t31078),(4,t31079),(5,t31080),(7,t31081),(8,t31082)])
theorem t12998_ok : checkTreeNode 11 72 7 [4,1,0,6,0,0,2,0,0,3] [] [] t12998 = true := by
  dsimp only [t12998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31077_ok,t31078_ok,t31079_ok,t31080_ok,t31081_ok,t31082_ok]
  decide +kernel
end Pure11L72
