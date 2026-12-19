import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230327 : CertTree := (.conflictDup 0 5 5 10)
theorem t230327_ok : checkTreeNode 11 72 19 [1,2,18,9,5,10,6,7,4,8] [] [] t230327 = true := by
  decide +kernel
def t230326 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230326_ok : checkTreeNode 11 72 19 [1,2,0,9,5,10,6,7,4,8] [18] [] t230326 = true := by
  decide +kernel
def t229838 : CertTree := (.branch false t230326 [(2,t230327)])
theorem t229838_ok : checkTreeNode 11 72 18 [1,2,0,9,5,10,6,7,4,8] [] [] t229838 = true := by
  dsimp only [t229838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230326_ok,t230327_ok]
  decide +kernel
def t228470 : CertTree := (.advance 6 9 t229838)
theorem t228470_ok : checkTreeNode 11 72 17 [1,2,0,9,5,10,6,7,4,8] [] [] t228470 = true := by
  dsimp only [t228470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229838_ok]
  decide +kernel
def t225844 : CertTree := (.advance 5 7 t228470)
theorem t225844_ok : checkTreeNode 11 72 16 [1,2,0,9,5,10,6,7,4,8] [] [] t225844 = true := by
  dsimp only [t225844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228470_ok]
  decide +kernel
def t220388 : CertTree := (.advance 4 6 t225844)
theorem t220388_ok : checkTreeNode 11 72 15 [1,2,0,9,5,10,6,7,4,8] [] [] t220388 = true := by
  dsimp only [t220388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225844_ok]
  decide +kernel
def t220387 : CertTree := (.conflictDup 1 4 7 10)
theorem t220387_ok : checkTreeNode 11 72 15 [1,2,7,14,5,13,6,11,4,8] [] [] t220387 = true := by
  decide +kernel
def t220386 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220386_ok : checkTreeNode 11 72 15 [1,2,7,0,5,13,6,11,4,8] [14] [] t220386 = true := by
  decide +kernel
def t207827 : CertTree := (.advance 3 5 t220388)
theorem t207827_ok : checkTreeNode 11 72 14 [1,2,0,9,5,10,6,7,4,8] [] [] t207827 = true := by
  dsimp only [t207827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220388_ok]
  decide +kernel
def t207826 : CertTree := (.branch false t220386 [(3,t220387)])
theorem t207826_ok : checkTreeNode 11 72 14 [1,2,7,0,5,13,6,11,4,8] [] [] t207826 = true := by
  dsimp only [t207826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220386_ok,t220387_ok]
  decide +kernel
def t207825 : CertTree := (.conflictDup 0 4 7 10)
theorem t207825_ok : checkTreeNode 11 72 14 [1,2,7,13,5,0,6,11,4,8] [] [] t207825 = true := by
  decide +kernel
def t207824 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207824_ok : checkTreeNode 11 72 14 [1,2,7,0,5,0,6,11,4,8] [13] [] t207824 = true := by
  decide +kernel
def t207823 : CertTree := (.conflictDup 5 7 7 9)
theorem t207823_ok : checkTreeNode 11 72 14 [1,2,7,0,5,11,6,13,4,8] [] [] t207823 = true := by
  decide +kernel
def t207822 : CertTree := (.conflictDup 1 4 4 7)
theorem t207822_ok : checkTreeNode 11 72 14 [1,2,7,13,5,11,6,0,4,8] [] [] t207822 = true := by
  decide +kernel
def t207821 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t207821_ok : checkTreeNode 11 72 14 [1,2,7,0,5,11,6,0,4,8] [13] [] t207821 = true := by
  decide +kernel
def t183763 : CertTree := (.conflictDup 3 6 6 9)
theorem t183763_ok : checkTreeNode 11 72 13 [1,2,0,9,5,8,12,6,4,7] [] [] t183763 = true := by
  decide +kernel
def t183762 : CertTree := (.conflictDup 1 3 3 5)
theorem t183762_ok : checkTreeNode 11 72 13 [1,2,12,9,5,8,0,6,4,7] [] [] t183762 = true := by
  decide +kernel
def t183761 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t183761_ok : checkTreeNode 11 72 13 [1,2,0,9,5,8,0,6,4,7] [12] [] t183761 = true := by
  decide +kernel
def t183760 : CertTree := (.conflictDup 4 6 7 10)
theorem t183760_ok : checkTreeNode 11 72 13 [1,2,0,8,5,12,9,6,4,7] [] [] t183760 = true := by
  decide +kernel
def t183759 : CertTree := (.conflictDup 0 3 6 8)
theorem t183759_ok : checkTreeNode 11 72 13 [1,2,12,8,5,0,9,6,4,7] [] [] t183759 = true := by
  decide +kernel
def t183758 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183758_ok : checkTreeNode 11 72 13 [1,2,0,8,5,0,9,6,4,7] [12] [] t183758 = true := by
  decide +kernel
def t183757 : CertTree := (.conflictDup 3 6 6 9)
theorem t183757_ok : checkTreeNode 11 72 13 [1,2,0,8,5,9,12,6,4,7] [] [] t183757 = true := by
  decide +kernel
def t183756 : CertTree := (.conflictDup 1 3 4 6)
theorem t183756_ok : checkTreeNode 11 72 13 [1,2,12,8,5,9,0,6,4,7] [] [] t183756 = true := by
  decide +kernel
def t183755 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t183755_ok : checkTreeNode 11 72 13 [1,2,0,8,5,9,0,6,4,7] [12] [] t183755 = true := by
  decide +kernel
def t183754 : CertTree := (.advance 6 8 t207827)
theorem t183754_ok : checkTreeNode 11 72 13 [1,2,0,9,5,10,6,7,4,8] [] [] t183754 = true := by
  dsimp only [t183754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207827_ok]
  decide +kernel
def t183753 : CertTree := (.branch false t207824 [(3,t207825),(5,t207826)])
theorem t183753_ok : checkTreeNode 11 72 13 [1,2,7,0,5,0,6,11,4,8] [] [] t183753 = true := by
  dsimp only [t183753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207824_ok,t207825_ok,t207826_ok]
  decide +kernel
def t183752 : CertTree := (.branch false t207821 [(3,t207822),(7,t207823)])
theorem t183752_ok : checkTreeNode 11 72 13 [1,2,7,0,5,11,6,0,4,8] [] [] t183752 = true := by
  dsimp only [t183752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207821_ok,t207822_ok,t207823_ok]
  decide +kernel
def t151512 : CertTree := (.branch false t183761 [(2,t183762),(6,t183763)])
theorem t151512_ok : checkTreeNode 11 72 12 [1,2,0,9,5,8,0,6,4,7] [] [] t151512 = true := by
  dsimp only [t151512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183761_ok,t183762_ok,t183763_ok]
  decide +kernel
def t151511 : CertTree := (.branch false t183758 [(2,t183759),(5,t183760)])
theorem t151511_ok : checkTreeNode 11 72 12 [1,2,0,8,5,0,9,6,4,7] [] [] t151511 = true := by
  dsimp only [t151511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183758_ok,t183759_ok,t183760_ok]
  decide +kernel
def t151510 : CertTree := (.branch false t183755 [(2,t183756),(6,t183757)])
theorem t151510_ok : checkTreeNode 11 72 12 [1,2,0,8,5,9,0,6,4,7] [] [] t151510 = true := by
  dsimp only [t151510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183755_ok,t183756_ok,t183757_ok]
  decide +kernel
def t151509 : CertTree := (.conflictDup 5 7 7 10)
theorem t151509_ok : checkTreeNode 11 72 12 [1,2,0,9,5,11,7,6,4,8] [] [] t151509 = true := by
  decide +kernel
def t151508 : CertTree := (.conflictDup 2 5 6 10)
theorem t151508_ok : checkTreeNode 11 72 12 [1,2,11,9,5,0,7,6,4,8] [] [] t151508 = true := by
  decide +kernel
def t151507 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151507_ok : checkTreeNode 11 72 12 [1,2,0,9,5,0,7,6,4,8] [11] [] t151507 = true := by
  decide +kernel
def t151506 : CertTree := (.conflictDup 5 7 7 10)
theorem t151506_ok : checkTreeNode 11 72 12 [1,2,0,7,5,11,8,6,4,9] [] [] t151506 = true := by
  decide +kernel
def t151505 : CertTree := (.conflictDup 1 3 8 10)
theorem t151505_ok : checkTreeNode 11 72 12 [1,2,11,7,5,0,8,6,4,9] [] [] t151505 = true := by
  decide +kernel
def t151504 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151504_ok : checkTreeNode 11 72 12 [1,2,0,7,5,0,8,6,4,9] [11] [] t151504 = true := by
  decide +kernel
def t151503 : CertTree := (.advance 8 10 t183754)
theorem t151503_ok : checkTreeNode 11 72 12 [1,2,0,9,5,10,6,7,4,8] [] [] t151503 = true := by
  dsimp only [t151503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183754_ok]
  decide +kernel
def t151502 : CertTree := (.advance 8 10 t183753)
theorem t151502_ok : checkTreeNode 11 72 12 [1,2,7,0,5,0,6,11,4,8] [] [] t151502 = true := by
  dsimp only [t151502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183753_ok]
  decide +kernel
def t151501 : CertTree := (.advance 8 10 t183752)
theorem t151501_ok : checkTreeNode 11 72 12 [1,2,7,0,5,11,6,0,4,8] [] [] t151501 = true := by
  dsimp only [t151501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183752_ok]
  decide +kernel
def t151500 : CertTree := (.dual 10001 [(476,p 0x2a520e3c73143188),(1429,p 0x1525071e398a)] [])
theorem t151500_ok : checkTreeNode 11 72 12 [1,2,7,11,5,0,6,0,4,8] [] [] t151500 = true := by
  decide +kernel
def t151499 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t151499_ok : checkTreeNode 11 72 12 [1,2,7,0,5,0,6,0,4,8] [11] [] t151499 = true := by
  decide +kernel
def t113212 : CertTree := (.advance 8 10 t151512)
theorem t113212_ok : checkTreeNode 11 72 11 [1,2,0,9,5,8,0,6,4,7] [] [] t113212 = true := by
  dsimp only [t113212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151512_ok]
  decide +kernel
def t113211 : CertTree := (.advance 8 10 t151511)
theorem t113211_ok : checkTreeNode 11 72 11 [1,2,0,8,5,0,9,6,4,7] [] [] t113211 = true := by
  dsimp only [t113211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151511_ok]
  decide +kernel
def t113210 : CertTree := (.advance 8 10 t151510)
theorem t113210_ok : checkTreeNode 11 72 11 [1,2,0,8,5,9,0,6,4,7] [] [] t113210 = true := by
  dsimp only [t113210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151510_ok]
  decide +kernel
def t113209 : CertTree := (.branch false t151507 [(2,t151508),(5,t151509)])
theorem t113209_ok : checkTreeNode 11 72 11 [1,2,0,9,5,0,7,6,4,8] [] [] t113209 = true := by
  dsimp only [t113209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151507_ok,t151508_ok,t151509_ok]
  decide +kernel
def t113208 : CertTree := (.branch false t151504 [(2,t151505),(5,t151506)])
theorem t113208_ok : checkTreeNode 11 72 11 [1,2,0,7,5,0,8,6,4,9] [] [] t113208 = true := by
  dsimp only [t113208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151504_ok,t151505_ok,t151506_ok]
  decide +kernel
def t113207 : CertTree := (.conflictDup 4 6 7 9)
theorem t113207_ok : checkTreeNode 11 72 11 [1,2,0,8,5,9,6,10,4,7] [] [] t113207 = true := by
  decide +kernel
def t113206 : CertTree := (.conflictDup 1 4 4 7)
theorem t113206_ok : checkTreeNode 11 72 11 [1,2,10,8,5,9,6,0,4,7] [] [] t113206 = true := by
  decide +kernel
def t113205 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113205_ok : checkTreeNode 11 72 11 [1,2,0,8,5,9,6,0,4,7] [10] [] t113205 = true := by
  decide +kernel
def t113204 : CertTree := (.advance 7 9 t151503)
theorem t113204_ok : checkTreeNode 11 72 11 [1,2,0,9,5,10,6,7,4,8] [] [] t113204 = true := by
  dsimp only [t113204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151503_ok]
  decide +kernel
def t113203 : CertTree := (.conflictDup 1 3 8 10)
theorem t113203_ok : checkTreeNode 11 72 11 [1,2,10,9,5,0,6,7,4,8] [] [] t113203 = true := by
  decide +kernel
def t113202 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t113202_ok : checkTreeNode 11 72 11 [1,2,0,9,5,0,6,7,4,8] [10] [] t113202 = true := by
  decide +kernel
def t113201 : CertTree := (.branch false t151499 [(3,t151500),(5,t151501),(7,t151502)])
theorem t113201_ok : checkTreeNode 11 72 11 [1,2,7,0,5,0,6,0,4,8] [] [] t113201 = true := by
  dsimp only [t113201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151499_ok,t151500_ok,t151501_ok,t151502_ok]
  decide +kernel
def t113200 : CertTree := (.conflictDup 3 5 7 9)
theorem t113200_ok : checkTreeNode 11 72 11 [1,2,0,9,5,6,7,10,4,8] [] [] t113200 = true := by
  decide +kernel
def t113199 : CertTree := (.conflictDup 1 3 8 10)
theorem t113199_ok : checkTreeNode 11 72 11 [1,2,10,9,5,6,7,0,4,8] [] [] t113199 = true := by
  decide +kernel
def t113198 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113198_ok : checkTreeNode 11 72 11 [1,2,0,9,5,6,7,0,4,8] [10] [] t113198 = true := by
  decide +kernel
def t113197 : CertTree := (.conflictDup 5 7 7 9)
theorem t113197_ok : checkTreeNode 11 72 11 [1,2,0,7,5,6,8,10,4,9] [] [] t113197 = true := by
  decide +kernel
def t113196 : CertTree := (.conflictDup 0 3 8 10)
theorem t113196_ok : checkTreeNode 11 72 11 [1,2,10,7,5,6,8,0,4,9] [] [] t113196 = true := by
  decide +kernel
def t113195 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113195_ok : checkTreeNode 11 72 11 [1,2,0,7,5,6,8,0,4,9] [10] [] t113195 = true := by
  decide +kernel
def t113194 : CertTree := (.conflictDup 3 6 7 10)
theorem t113194_ok : checkTreeNode 11 72 11 [1,2,0,6,5,10,7,9,4,8] [] [] t113194 = true := by
  decide +kernel
def t113193 : CertTree := (.conflictDup 1 3 8 10)
theorem t113193_ok : checkTreeNode 11 72 11 [1,2,10,6,5,0,7,9,4,8] [] [] t113193 = true := by
  decide +kernel
def t113192 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t113192_ok : checkTreeNode 11 72 11 [1,2,0,6,5,0,7,9,4,8] [10] [] t113192 = true := by
  decide +kernel
def t113191 : CertTree := (.conflictDup 4 6 7 9)
theorem t113191_ok : checkTreeNode 11 72 11 [1,2,0,6,5,9,7,10,4,8] [] [] t113191 = true := by
  decide +kernel
def t113190 : CertTree := (.conflictDup 1 3 8 10)
theorem t113190_ok : checkTreeNode 11 72 11 [1,2,10,6,5,9,7,0,4,8] [] [] t113190 = true := by
  decide +kernel
def t113189 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113189_ok : checkTreeNode 11 72 11 [1,2,0,6,5,9,7,0,4,8] [10] [] t113189 = true := by
  decide +kernel
def t113188 : CertTree := (.conflictDup 3 6 7 10)
theorem t113188_ok : checkTreeNode 11 72 11 [1,2,0,6,5,10,7,8,4,9] [] [] t113188 = true := by
  decide +kernel
def t113187 : CertTree := (.conflictDup 0 3 8 10)
theorem t113187_ok : checkTreeNode 11 72 11 [1,2,10,6,5,0,7,8,4,9] [] [] t113187 = true := by
  decide +kernel
def t113186 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t113186_ok : checkTreeNode 11 72 11 [1,2,0,6,5,0,7,8,4,9] [10] [] t113186 = true := by
  decide +kernel
def t113185 : CertTree := (.conflictDup 3 6 6 8)
theorem t113185_ok : checkTreeNode 11 72 11 [1,2,0,6,5,7,8,10,4,9] [] [] t113185 = true := by
  decide +kernel
def t113184 : CertTree := (.conflictDup 0 3 8 10)
theorem t113184_ok : checkTreeNode 11 72 11 [1,2,10,6,5,7,8,0,4,9] [] [] t113184 = true := by
  decide +kernel
def t113183 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113183_ok : checkTreeNode 11 72 11 [1,2,0,6,5,7,8,0,4,9] [10] [] t113183 = true := by
  decide +kernel
def t74259 : CertTree := (.conflictDup 5 7 7 10)
theorem t74259_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,8,6,4,7] [] [] t74259 = true := by
  decide +kernel
def t74258 : CertTree := (.conflictDup 3 5 6 8)
theorem t74258_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,8,6,4,7] [] [] t74258 = true := by
  decide +kernel
def t74257 : CertTree := (.conflictDup 1 3 8 10)
theorem t74257_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,8,6,4,7] [] [] t74257 = true := by
  decide +kernel
def t74256 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74256_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,8,6,4,7] [9] [] t74256 = true := by
  decide +kernel
def t74255 : CertTree := (.conflictDup 5 7 7 10)
theorem t74255_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,9,6,4,7] [] [] t74255 = true := by
  decide +kernel
def t74254 : CertTree := (.advance 7 9 t113212)
theorem t74254_ok : checkTreeNode 11 72 10 [1,2,0,9,5,8,0,6,4,7] [] [] t74254 = true := by
  dsimp only [t74254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113212_ok]
  decide +kernel
def t74253 : CertTree := (.conflictDup 1 3 8 10)
theorem t74253_ok : checkTreeNode 11 72 10 [1,2,9,0,5,8,0,6,4,7] [] [] t74253 = true := by
  decide +kernel
def t74252 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t74252_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,0,6,4,7] [9] [] t74252 = true := by
  decide +kernel
def t74251 : CertTree := (.advance 7 9 t113211)
theorem t74251_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,9,6,4,7] [] [] t74251 = true := by
  dsimp only [t74251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113211_ok]
  decide +kernel
def t74250 : CertTree := (.advance 7 9 t113210)
theorem t74250_ok : checkTreeNode 11 72 10 [1,2,0,8,5,9,0,6,4,7] [] [] t74250 = true := by
  dsimp only [t74250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113210_ok]
  decide +kernel
def t74249 : CertTree := (.conflictDup 1 3 8 10)
theorem t74249_ok : checkTreeNode 11 72 10 [1,2,9,8,5,0,0,6,4,7] [] [] t74249 = true := by
  decide +kernel
def t74248 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t74248_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,0,6,4,7] [9] [] t74248 = true := by
  decide +kernel
def t74247 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t74247_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,7,6,4,8] [] [] t74247 = true := by
  decide +kernel
def t74246 : CertTree := (.advance 7 9 t113209)
theorem t74246_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,7,6,4,8] [] [] t74246 = true := by
  dsimp only [t74246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113209_ok]
  decide +kernel
def t74245 : CertTree := (.conflictDup 0 3 8 10)
theorem t74245_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,7,6,4,8] [] [] t74245 = true := by
  decide +kernel
def t74244 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74244_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,7,6,4,8] [9] [] t74244 = true := by
  decide +kernel
def t74243 : CertTree := (.conflictDup 3 5 8 10)
theorem t74243_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,0,6,4,9] [] [] t74243 = true := by
  decide +kernel
def t74242 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74242_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,9,6,4,0] [] [] t74242 = true := by
  decide +kernel
def t74241 : CertTree := (.conflictDup 0 3 4 6)
theorem t74241_ok : checkTreeNode 11 72 10 [1,2,9,8,5,7,0,6,4,0] [] [] t74241 = true := by
  decide +kernel
def t74240 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t74240_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,0,6,4,0] [9] [] t74240 = true := by
  decide +kernel
def t74239 : CertTree := (.advance 7 9 t113208)
theorem t74239_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,8,6,4,9] [] [] t74239 = true := by
  dsimp only [t74239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113208_ok]
  decide +kernel
def t74238 : CertTree := (.conflictDup 4 6 6 8)
theorem t74238_ok : checkTreeNode 11 72 10 [1,2,0,7,5,9,8,6,4,0] [] [] t74238 = true := by
  decide +kernel
def t74237 : CertTree := (.conflictDup 1 4 6 9)
theorem t74237_ok : checkTreeNode 11 72 10 [1,2,9,7,5,0,8,6,4,0] [] [] t74237 = true := by
  decide +kernel
def t74236 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t74236_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,8,6,4,0] [9] [] t74236 = true := by
  decide +kernel
def t74235 : CertTree := (.conflictDup 4 6 8 10)
theorem t74235_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,0,6,4,9] [] [] t74235 = true := by
  decide +kernel
def t74234 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74234_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,9,6,4,0] [] [] t74234 = true := by
  decide +kernel
def t74233 : CertTree := (.conflictDup 0 3 3 5)
theorem t74233_ok : checkTreeNode 11 72 10 [1,2,9,7,5,8,0,6,4,0] [] [] t74233 = true := by
  decide +kernel
def t74232 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t74232_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,0,6,4,0] [9] [] t74232 = true := by
  decide +kernel
def t74231 : CertTree := (.conflictDup 4 6 6 8)
theorem t74231_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,6,8,4,7] [] [] t74231 = true := by
  decide +kernel
def t74230 : CertTree := (.conflictDup 3 5 6 8)
theorem t74230_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,6,8,4,7] [] [] t74230 = true := by
  decide +kernel
def t74229 : CertTree := (.conflictDup 1 3 8 10)
theorem t74229_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,6,8,4,7] [] [] t74229 = true := by
  decide +kernel
def t74228 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74228_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,6,8,4,7] [9] [] t74228 = true := by
  decide +kernel
def t74227 : CertTree := (.conflictDup 4 6 7 9)
theorem t74227_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,6,9,4,7] [] [] t74227 = true := by
  decide +kernel
def t74226 : CertTree := (.conflictDup 3 5 5 7)
theorem t74226_ok : checkTreeNode 11 72 10 [1,2,0,9,5,8,6,0,4,7] [] [] t74226 = true := by
  decide +kernel
def t74225 : CertTree := (.conflictDup 1 3 8 10)
theorem t74225_ok : checkTreeNode 11 72 10 [1,2,9,0,5,8,6,0,4,7] [] [] t74225 = true := by
  decide +kernel
def t74224 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t74224_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,6,0,4,7] [9] [] t74224 = true := by
  decide +kernel
def t74223 : CertTree := (.conflictDup 3 5 7 9)
theorem t74223_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,6,9,4,7] [] [] t74223 = true := by
  decide +kernel
def t74222 : CertTree := (.branch false t113205 [(2,t113206),(7,t113207)])
theorem t74222_ok : checkTreeNode 11 72 10 [1,2,0,8,5,9,6,0,4,7] [] [] t74222 = true := by
  dsimp only [t74222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113205_ok,t113206_ok,t113207_ok]
  decide +kernel
def t74221 : CertTree := (.conflictDup 1 3 8 10)
theorem t74221_ok : checkTreeNode 11 72 10 [1,2,9,8,5,0,6,0,4,7] [] [] t74221 = true := by
  decide +kernel
def t74220 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t74220_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,6,0,4,7] [9] [] t74220 = true := by
  decide +kernel
def t74219 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t74219_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,6,7,4,8] [] [] t74219 = true := by
  decide +kernel
def t74218 : CertTree := (.branch false t113202 [(2,t113203),(5,t113204)])
theorem t74218_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,6,7,4,8] [] [] t74218 = true := by
  dsimp only [t74218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113202_ok,t113203_ok,t113204_ok]
  decide +kernel
def t74217 : CertTree := (.conflictDup 0 3 8 10)
theorem t74217_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,6,7,4,8] [] [] t74217 = true := by
  decide +kernel
def t74216 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74216_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,6,7,4,8] [9] [] t74216 = true := by
  decide +kernel
def t74215 : CertTree := (.conflictDup 4 6 8 10)
theorem t74215_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,6,0,4,9] [] [] t74215 = true := by
  decide +kernel
def t74214 : CertTree := (.conflictDup 4 6 7 9)
theorem t74214_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,6,9,4,0] [] [] t74214 = true := by
  decide +kernel
def t74213 : CertTree := (.conflictDup 0 4 4 7)
theorem t74213_ok : checkTreeNode 11 72 10 [1,2,9,7,5,8,6,0,4,0] [] [] t74213 = true := by
  decide +kernel
def t74212 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74212_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,6,0,4,0] [9] [] t74212 = true := by
  decide +kernel
def t74211 : CertTree := (.advance 0 3 t113201)
theorem t74211_ok : checkTreeNode 11 72 10 [1,2,7,0,5,0,6,0,4,8] [] [] t74211 = true := by
  dsimp only [t74211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113201_ok]
  decide +kernel
def t74210 : CertTree := (.conflictDup 5 7 7 9)
theorem t74210_ok : checkTreeNode 11 72 10 [1,2,0,0,5,6,7,9,4,8] [] [] t74210 = true := by
  decide +kernel
def t74209 : CertTree := (.branch false t113198 [(2,t113199),(7,t113200)])
theorem t74209_ok : checkTreeNode 11 72 10 [1,2,0,9,5,6,7,0,4,8] [] [] t74209 = true := by
  dsimp only [t74209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113198_ok,t113199_ok,t113200_ok]
  decide +kernel
def t74208 : CertTree := (.conflictDup 0 3 8 10)
theorem t74208_ok : checkTreeNode 11 72 10 [1,2,9,0,5,6,7,0,4,8] [] [] t74208 = true := by
  decide +kernel
def t74207 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t74207_ok : checkTreeNode 11 72 10 [1,2,0,0,5,6,7,0,4,8] [9] [] t74207 = true := by
  decide +kernel
def t74206 : CertTree := (.branch false t113195 [(2,t113196),(7,t113197)])
theorem t74206_ok : checkTreeNode 11 72 10 [1,2,0,7,5,6,8,0,4,9] [] [] t74206 = true := by
  dsimp only [t74206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113195_ok,t113196_ok,t113197_ok]
  decide +kernel
def t74205 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74205_ok : checkTreeNode 11 72 10 [1,2,0,7,5,6,8,9,4,0] [] [] t74205 = true := by
  decide +kernel
def t74204 : CertTree := (.conflictDup 0 4 4 7)
theorem t74204_ok : checkTreeNode 11 72 10 [1,2,9,7,5,6,8,0,4,0] [] [] t74204 = true := by
  decide +kernel
def t74203 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74203_ok : checkTreeNode 11 72 10 [1,2,0,7,5,6,8,0,4,0] [9] [] t74203 = true := by
  decide +kernel
def t74202 : CertTree := (.branch false t113192 [(2,t113193),(5,t113194)])
theorem t74202_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,7,9,4,8] [] [] t74202 = true := by
  dsimp only [t74202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113192_ok,t113193_ok,t113194_ok]
  decide +kernel
def t74201 : CertTree := (.branch false t113189 [(2,t113190),(7,t113191)])
theorem t74201_ok : checkTreeNode 11 72 10 [1,2,0,6,5,9,7,0,4,8] [] [] t74201 = true := by
  dsimp only [t74201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113189_ok,t113190_ok,t113191_ok]
  decide +kernel
def t74200 : CertTree := (.conflictDup 0 3 8 10)
theorem t74200_ok : checkTreeNode 11 72 10 [1,2,9,6,5,0,7,0,4,8] [] [] t74200 = true := by
  decide +kernel
def t74199 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t74199_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,7,0,4,8] [9] [] t74199 = true := by
  decide +kernel
def t74198 : CertTree := (.branch false t113186 [(2,t113187),(5,t113188)])
theorem t74198_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,7,8,4,9] [] [] t74198 = true := by
  dsimp only [t74198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113186_ok,t113187_ok,t113188_ok]
  decide +kernel
def t74197 : CertTree := (.dual 10 [(1,p 0x15294914a40a51c528c34518828c2)] [])
theorem t74197_ok : checkTreeNode 11 72 10 [1,2,0,6,5,9,7,8,4,0] [] [] t74197 = true := by
  decide +kernel
def t74196 : CertTree := (.conflictDup 0 3 7 9)
theorem t74196_ok : checkTreeNode 11 72 10 [1,2,9,6,5,0,7,8,4,0] [] [] t74196 = true := by
  decide +kernel
def t74195 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t74195_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,7,8,4,0] [9] [] t74195 = true := by
  decide +kernel
def t74194 : CertTree := (.conflictDup 4 6 8 10)
theorem t74194_ok : checkTreeNode 11 72 10 [1,2,0,6,5,8,7,0,4,9] [] [] t74194 = true := by
  decide +kernel
def t74193 : CertTree := (.conflictDup 4 6 7 9)
theorem t74193_ok : checkTreeNode 11 72 10 [1,2,0,6,5,8,7,9,4,0] [] [] t74193 = true := by
  decide +kernel
def t74192 : CertTree := (.conflictDup 2 4 5 7)
theorem t74192_ok : checkTreeNode 11 72 10 [1,2,9,6,5,8,7,0,4,0] [] [] t74192 = true := by
  decide +kernel
def t74191 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74191_ok : checkTreeNode 11 72 10 [1,2,0,6,5,8,7,0,4,0] [9] [] t74191 = true := by
  decide +kernel
def t74190 : CertTree := (.branch false t113183 [(2,t113184),(7,t113185)])
theorem t74190_ok : checkTreeNode 11 72 10 [1,2,0,6,5,7,8,0,4,9] [] [] t74190 = true := by
  dsimp only [t74190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113183_ok,t113184_ok,t113185_ok]
  decide +kernel
def t74189 : CertTree := (.dual 10 [(1,p 0x15294914a40a51c528c34518828c2)] [])
theorem t74189_ok : checkTreeNode 11 72 10 [1,2,0,6,5,7,8,9,4,0] [] [] t74189 = true := by
  decide +kernel
def t74188 : CertTree := (.conflictDup 2 4 5 7)
theorem t74188_ok : checkTreeNode 11 72 10 [1,2,9,6,5,7,8,0,4,0] [] [] t74188 = true := by
  decide +kernel
def t74187 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74187_ok : checkTreeNode 11 72 10 [1,2,0,6,5,7,8,0,4,0] [9] [] t74187 = true := by
  decide +kernel
def t41643 : CertTree := (.branch false t74256 [(2,t74257),(3,t74258),(5,t74259)])
theorem t41643_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,8,6,4,7] [] [] t41643 = true := by
  dsimp only [t41643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74256_ok,t74257_ok,t74258_ok,t74259_ok]
  decide +kernel
def t41642 : CertTree := (.branch false t74252 [(2,t74253),(3,t74254),(6,t74255)])
theorem t41642_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,0,6,4,7] [] [] t41642 = true := by
  dsimp only [t41642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74252_ok,t74253_ok,t74254_ok,t74255_ok]
  decide +kernel
def t41641 : CertTree := (.branch false t74248 [(2,t74249),(5,t74250),(6,t74251)])
theorem t41641_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,0,6,4,7] [] [] t41641 = true := by
  dsimp only [t41641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74248_ok,t74249_ok,t74250_ok,t74251_ok]
  decide +kernel
def t41640 : CertTree := (.conflictDup 0 3 8 10)
theorem t41640_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,0,6,4,7] [] [] t41640 = true := by
  decide +kernel
def t41639 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t41639_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,0,6,4,7] [8] [] t41639 = true := by
  decide +kernel
def t41638 : CertTree := (.branch false t74244 [(2,t74245),(3,t74246),(5,t74247)])
theorem t41638_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,7,6,4,8] [] [] t41638 = true := by
  dsimp only [t41638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74244_ok,t74245_ok,t74246_ok,t74247_ok]
  decide +kernel
def t41637 : CertTree := (.conflictDup 4 6 6 8)
theorem t41637_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,7,6,4,0] [] [] t41637 = true := by
  decide +kernel
def t41636 : CertTree := (.conflictDup 3 5 6 8)
theorem t41636_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,7,6,4,0] [] [] t41636 = true := by
  decide +kernel
def t41635 : CertTree := (.conflictDup 1 3 7 9)
theorem t41635_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,7,6,4,0] [] [] t41635 = true := by
  decide +kernel
def t41634 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t41634_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,7,6,4,0] [8] [] t41634 = true := by
  decide +kernel
def t41633 : CertTree := (.conflictDup 4 6 8 10)
theorem t41633_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,0,6,4,8] [] [] t41633 = true := by
  decide +kernel
def t41632 : CertTree := (.dual 3 [(1,p 0x15294914a40d1c318818c2)] [])
theorem t41632_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,8,6,4,0] [] [] t41632 = true := by
  decide +kernel
def t41631 : CertTree := (.branch false t74240 [(2,t74241),(6,t74242),(9,t74243)])
theorem t41631_ok : checkTreeNode 11 72 9 [1,2,0,8,5,7,0,6,4,0] [] [] t41631 = true := by
  dsimp only [t41631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74240_ok,t74241_ok,t74242_ok,t74243_ok]
  decide +kernel
def t41630 : CertTree := (.conflictDup 1 3 7 9)
theorem t41630_ok : checkTreeNode 11 72 9 [1,2,8,0,5,7,0,6,4,0] [] [] t41630 = true := by
  decide +kernel
def t41629 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t41629_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,0,6,4,0] [8] [] t41629 = true := by
  decide +kernel
def t41628 : CertTree := (.conflictDup 3 5 8 10)
theorem t41628_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,0,6,4,8] [] [] t41628 = true := by
  decide +kernel
def t41627 : CertTree := (.branch false t74236 [(2,t74237),(5,t74238),(9,t74239)])
theorem t41627_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,8,6,4,0] [] [] t41627 = true := by
  dsimp only [t41627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74236_ok,t74237_ok,t74238_ok,t74239_ok]
  decide +kernel
def t41626 : CertTree := (.branch false t74232 [(2,t74233),(6,t74234),(9,t74235)])
theorem t41626_ok : checkTreeNode 11 72 9 [1,2,0,7,5,8,0,6,4,0] [] [] t41626 = true := by
  dsimp only [t41626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74232_ok,t74233_ok,t74234_ok,t74235_ok]
  decide +kernel
def t41625 : CertTree := (.conflictDup 1 3 7 9)
theorem t41625_ok : checkTreeNode 11 72 9 [1,2,8,7,5,0,0,6,4,0] [] [] t41625 = true := by
  decide +kernel
def t41624 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t41624_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,0,6,4,0] [8] [] t41624 = true := by
  decide +kernel
def t41623 : CertTree := (.branch false t74228 [(2,t74229),(3,t74230),(5,t74231)])
theorem t41623_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,6,8,4,7] [] [] t41623 = true := by
  dsimp only [t41623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74228_ok,t74229_ok,t74230_ok,t74231_ok]
  decide +kernel
def t41622 : CertTree := (.branch false t74224 [(2,t74225),(3,t74226),(7,t74227)])
theorem t41622_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,6,0,4,7] [] [] t41622 = true := by
  dsimp only [t41622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74224_ok,t74225_ok,t74226_ok,t74227_ok]
  decide +kernel
def t41621 : CertTree := (.branch false t74220 [(2,t74221),(5,t74222),(7,t74223)])
theorem t41621_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,6,0,4,7] [] [] t41621 = true := by
  dsimp only [t41621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74220_ok,t74221_ok,t74222_ok,t74223_ok]
  decide +kernel
def t41620 : CertTree := (.conflictDup 0 3 8 10)
theorem t41620_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,6,0,4,7] [] [] t41620 = true := by
  decide +kernel
def t41619 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t41619_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,6,0,4,7] [8] [] t41619 = true := by
  decide +kernel
def t41618 : CertTree := (.branch false t74216 [(2,t74217),(3,t74218),(5,t74219)])
theorem t41618_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,6,7,4,8] [] [] t41618 = true := by
  dsimp only [t41618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74216_ok,t74217_ok,t74218_ok,t74219_ok]
  decide +kernel
def t41617 : CertTree := (.conflictDup 4 6 6 8)
theorem t41617_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,6,7,4,0] [] [] t41617 = true := by
  decide +kernel
def t41616 : CertTree := (.conflictDup 3 5 6 8)
theorem t41616_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,6,7,4,0] [] [] t41616 = true := by
  decide +kernel
def t41615 : CertTree := (.conflictDup 0 3 7 9)
theorem t41615_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,6,7,4,0] [] [] t41615 = true := by
  decide +kernel
def t41614 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t41614_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,6,7,4,0] [8] [] t41614 = true := by
  decide +kernel
def t41613 : CertTree := (.conflictDup 4 6 8 10)
theorem t41613_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,6,0,4,8] [] [] t41613 = true := by
  decide +kernel
def t41612 : CertTree := (.conflictDup 4 6 7 9)
theorem t41612_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,6,8,4,0] [] [] t41612 = true := by
  decide +kernel
def t41611 : CertTree := (.conflictDup 3 5 5 7)
theorem t41611_ok : checkTreeNode 11 72 9 [1,2,0,8,5,7,6,0,4,0] [] [] t41611 = true := by
  decide +kernel
def t41610 : CertTree := (.dual 4 [(1,p 0xa94a4932107162106),(1,p 0xa94a4884202108)] [])
theorem t41610_ok : checkTreeNode 11 72 9 [1,2,8,0,5,7,6,0,4,0] [] [] t41610 = true := by
  decide +kernel
def t41609 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t41609_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,6,0,4,0] [8] [] t41609 = true := by
  decide +kernel
def t41608 : CertTree := (.conflictDup 3 5 8 10)
theorem t41608_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,6,0,4,8] [] [] t41608 = true := by
  decide +kernel
def t41607 : CertTree := (.conflictDup 3 5 7 9)
theorem t41607_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,6,8,4,0] [] [] t41607 = true := by
  decide +kernel
def t41606 : CertTree := (.branch false t74212 [(2,t74213),(7,t74214),(9,t74215)])
theorem t41606_ok : checkTreeNode 11 72 9 [1,2,0,7,5,8,6,0,4,0] [] [] t41606 = true := by
  dsimp only [t41606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74212_ok,t74213_ok,t74214_ok,t74215_ok]
  decide +kernel
def t41605 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t41605_ok : checkTreeNode 11 72 9 [1,2,8,7,5,0,6,0,4,0] [] [] t41605 = true := by
  decide +kernel
def t41604 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t41604_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,6,0,4,0] [8] [] t41604 = true := by
  decide +kernel
def t41603 : CertTree := (.advance 1 3 t74211)
theorem t41603_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,6,0,4,8] [] [] t41603 = true := by
  dsimp only [t41603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74211_ok]
  decide +kernel
def t41602 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c831468a41852082902),(1,p 0x2a52923c63142908),(5,p 0xa94a4863182108)] [])
theorem t41602_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,6,8,4,0] [] [] t41602 = true := by
  decide +kernel
def t41601 : CertTree := (.dual 4 [(1,p 0xa94a4932107162106),(1,p 0xa94a4884202108)] [])
theorem t41601_ok : checkTreeNode 11 72 9 [1,2,7,0,5,8,6,0,4,0] [] [] t41601 = true := by
  decide +kernel
def t41600 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t41600_ok : checkTreeNode 11 72 9 [1,2,7,8,5,0,6,0,4,0] [] [] t41600 = true := by
  decide +kernel
def t41599 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t41599_ok : checkTreeNode 11 72 9 [1,2,7,0,5,0,6,0,4,0] [8] [] t41599 = true := by
  decide +kernel
def t41598 : CertTree := (.branch false t74207 [(2,t74208),(3,t74209),(7,t74210)])
theorem t41598_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,7,0,4,8] [] [] t41598 = true := by
  dsimp only [t41598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74207_ok,t74208_ok,t74209_ok,t74210_ok]
  decide +kernel
def t41597 : CertTree := (.dual 3 [(1,p 0x15294914a40d1c318818c2)] [])
theorem t41597_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,7,8,4,0] [] [] t41597 = true := by
  decide +kernel
def t41596 : CertTree := (.conflictDup 3 5 5 7)
theorem t41596_ok : checkTreeNode 11 72 9 [1,2,0,8,5,6,7,0,4,0] [] [] t41596 = true := by
  decide +kernel
def t41595 : CertTree := (.conflictDup 0 3 4 6)
theorem t41595_ok : checkTreeNode 11 72 9 [1,2,8,0,5,6,7,0,4,0] [] [] t41595 = true := by
  decide +kernel
def t41594 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t41594_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,7,0,4,0] [8] [] t41594 = true := by
  decide +kernel
def t41593 : CertTree := (.conflictDup 3 5 8 10)
theorem t41593_ok : checkTreeNode 11 72 9 [1,2,0,7,5,6,0,0,4,8] [] [] t41593 = true := by
  decide +kernel
def t41592 : CertTree := (.conflictDup 3 5 7 9)
theorem t41592_ok : checkTreeNode 11 72 9 [1,2,0,7,5,6,0,8,4,0] [] [] t41592 = true := by
  decide +kernel
def t41591 : CertTree := (.branch false t74203 [(2,t74204),(7,t74205),(9,t74206)])
theorem t41591_ok : checkTreeNode 11 72 9 [1,2,0,7,5,6,8,0,4,0] [] [] t41591 = true := by
  dsimp only [t41591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74203_ok,t74204_ok,t74205_ok,t74206_ok]
  decide +kernel
def t41590 : CertTree := (.conflictDup 0 3 4 6)
theorem t41590_ok : checkTreeNode 11 72 9 [1,2,8,7,5,6,0,0,4,0] [] [] t41590 = true := by
  decide +kernel
def t41589 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t41589_ok : checkTreeNode 11 72 9 [1,2,0,7,5,6,0,0,4,0] [8] [] t41589 = true := by
  decide +kernel
def t41588 : CertTree := (.branch false t74199 [(2,t74200),(5,t74201),(7,t74202)])
theorem t41588_ok : checkTreeNode 11 72 9 [1,2,0,6,5,0,7,0,4,8] [] [] t41588 = true := by
  dsimp only [t41588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74199_ok,t74200_ok,t74201_ok,t74202_ok]
  decide +kernel
def t41587 : CertTree := (.branch false t74195 [(2,t74196),(5,t74197),(9,t74198)])
theorem t41587_ok : checkTreeNode 11 72 9 [1,2,0,6,5,0,7,8,4,0] [] [] t41587 = true := by
  dsimp only [t41587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74195_ok,t74196_ok,t74197_ok,t74198_ok]
  decide +kernel
def t41586 : CertTree := (.branch false t74191 [(2,t74192),(7,t74193),(9,t74194)])
theorem t41586_ok : checkTreeNode 11 72 9 [1,2,0,6,5,8,7,0,4,0] [] [] t41586 = true := by
  dsimp only [t41586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74191_ok,t74192_ok,t74193_ok,t74194_ok]
  decide +kernel
def t41585 : CertTree := (.conflictDup 0 3 3 5)
theorem t41585_ok : checkTreeNode 11 72 9 [1,2,8,6,5,0,7,0,4,0] [] [] t41585 = true := by
  decide +kernel
def t41584 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t41584_ok : checkTreeNode 11 72 9 [1,2,0,6,5,0,7,0,4,0] [8] [] t41584 = true := by
  decide +kernel
def t41583 : CertTree := (.conflictDup 4 6 8 10)
theorem t41583_ok : checkTreeNode 11 72 9 [1,2,0,6,5,7,0,0,4,8] [] [] t41583 = true := by
  decide +kernel
def t41582 : CertTree := (.conflictDup 4 6 7 9)
theorem t41582_ok : checkTreeNode 11 72 9 [1,2,0,6,5,7,0,8,4,0] [] [] t41582 = true := by
  decide +kernel
def t41581 : CertTree := (.branch false t74187 [(2,t74188),(7,t74189),(9,t74190)])
theorem t41581_ok : checkTreeNode 11 72 9 [1,2,0,6,5,7,8,0,4,0] [] [] t41581 = true := by
  dsimp only [t41581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74187_ok,t74188_ok,t74189_ok,t74190_ok]
  decide +kernel
def t41580 : CertTree := (.conflictDup 0 3 3 5)
theorem t41580_ok : checkTreeNode 11 72 9 [1,2,8,6,5,7,0,0,4,0] [] [] t41580 = true := by
  decide +kernel
def t41579 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t41579_ok : checkTreeNode 11 72 9 [1,2,0,6,5,7,0,0,4,0] [8] [] t41579 = true := by
  decide +kernel
def t19919 : CertTree := (.branch false t41639 [(2,t41640),(3,t41641),(5,t41642),(6,t41643)])
theorem t19919_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,0,6,4,7] [] [] t19919 = true := by
  dsimp only [t19919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41639_ok,t41640_ok,t41641_ok,t41642_ok,t41643_ok]
  decide +kernel
def t19918 : CertTree := (.branch false t41634 [(2,t41635),(3,t41636),(5,t41637),(9,t41638)])
theorem t19918_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,7,6,4,0] [] [] t19918 = true := by
  dsimp only [t19918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41634_ok,t41635_ok,t41636_ok,t41637_ok,t41638_ok]
  decide +kernel
def t19917 : CertTree := (.branch false t41629 [(2,t41630),(3,t41631),(6,t41632),(9,t41633)])
theorem t19917_ok : checkTreeNode 11 72 8 [1,2,0,0,5,7,0,6,4,0] [] [] t19917 = true := by
  dsimp only [t19917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41629_ok,t41630_ok,t41631_ok,t41632_ok,t41633_ok]
  decide +kernel
def t19916 : CertTree := (.branch false t41624 [(2,t41625),(5,t41626),(6,t41627),(9,t41628)])
theorem t19916_ok : checkTreeNode 11 72 8 [1,2,0,7,5,0,0,6,4,0] [] [] t19916 = true := by
  dsimp only [t19916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41624_ok,t41625_ok,t41626_ok,t41627_ok,t41628_ok]
  decide +kernel
def t19915 : CertTree := (.conflictDup 0 3 7 9)
theorem t19915_ok : checkTreeNode 11 72 8 [1,2,7,0,5,0,0,6,4,0] [] [] t19915 = true := by
  decide +kernel
def t19914 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t19914_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,0,6,4,0] [7] [] t19914 = true := by
  decide +kernel
def t19913 : CertTree := (.branch false t41619 [(2,t41620),(3,t41621),(5,t41622),(7,t41623)])
theorem t19913_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,6,0,4,7] [] [] t19913 = true := by
  dsimp only [t19913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41619_ok,t41620_ok,t41621_ok,t41622_ok,t41623_ok]
  decide +kernel
def t19912 : CertTree := (.branch false t41614 [(2,t41615),(3,t41616),(5,t41617),(9,t41618)])
theorem t19912_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,6,7,4,0] [] [] t19912 = true := by
  dsimp only [t19912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41614_ok,t41615_ok,t41616_ok,t41617_ok,t41618_ok]
  decide +kernel
def t19911 : CertTree := (.branch false t41609 [(2,t41610),(3,t41611),(7,t41612),(9,t41613)])
theorem t19911_ok : checkTreeNode 11 72 8 [1,2,0,0,5,7,6,0,4,0] [] [] t19911 = true := by
  dsimp only [t19911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41609_ok,t41610_ok,t41611_ok,t41612_ok,t41613_ok]
  decide +kernel
def t19910 : CertTree := (.branch false t41604 [(2,t41605),(5,t41606),(7,t41607),(9,t41608)])
theorem t19910_ok : checkTreeNode 11 72 8 [1,2,0,7,5,0,6,0,4,0] [] [] t19910 = true := by
  dsimp only [t19910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41604_ok,t41605_ok,t41606_ok,t41607_ok,t41608_ok]
  decide +kernel
def t19909 : CertTree := (.branch false t41599 [(3,t41600),(5,t41601),(7,t41602),(9,t41603)])
theorem t19909_ok : checkTreeNode 11 72 8 [1,2,7,0,5,0,6,0,4,0] [] [] t19909 = true := by
  dsimp only [t19909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41599_ok,t41600_ok,t41601_ok,t41602_ok,t41603_ok]
  decide +kernel
def t19908 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t19908_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,6,0,4,0] [7] [] t19908 = true := by
  decide +kernel
def t19907 : CertTree := (.conflictDup 4 6 8 10)
theorem t19907_ok : checkTreeNode 11 72 8 [1,2,0,0,5,6,0,0,4,7] [] [] t19907 = true := by
  decide +kernel
def t19906 : CertTree := (.conflictDup 4 6 7 9)
theorem t19906_ok : checkTreeNode 11 72 8 [1,2,0,0,5,6,0,7,4,0] [] [] t19906 = true := by
  decide +kernel
def t19905 : CertTree := (.branch false t41594 [(2,t41595),(3,t41596),(7,t41597),(9,t41598)])
theorem t19905_ok : checkTreeNode 11 72 8 [1,2,0,0,5,6,7,0,4,0] [] [] t19905 = true := by
  dsimp only [t19905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41594_ok,t41595_ok,t41596_ok,t41597_ok,t41598_ok]
  decide +kernel
def t19904 : CertTree := (.branch false t41589 [(2,t41590),(6,t41591),(7,t41592),(9,t41593)])
theorem t19904_ok : checkTreeNode 11 72 8 [1,2,0,7,5,6,0,0,4,0] [] [] t19904 = true := by
  dsimp only [t19904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41589_ok,t41590_ok,t41591_ok,t41592_ok,t41593_ok]
  decide +kernel
def t19903 : CertTree := (.dual 10005 [(455,p 0x1529492aa92730939478c41862083102),(2727,p 0x2a52924c739c2108),(1363,p 0xa94a48739c2108)] [])
theorem t19903_ok : checkTreeNode 11 72 8 [1,2,7,0,5,6,0,0,4,0] [] [] t19903 = true := by
  decide +kernel
def t19902 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t19902_ok : checkTreeNode 11 72 8 [1,2,0,0,5,6,0,0,4,0] [7] [] t19902 = true := by
  decide +kernel
def t19901 : CertTree := (.conflictDup 3 5 8 10)
theorem t19901_ok : checkTreeNode 11 72 8 [1,2,0,6,5,0,0,0,4,7] [] [] t19901 = true := by
  decide +kernel
def t19900 : CertTree := (.conflictDup 3 5 7 9)
theorem t19900_ok : checkTreeNode 11 72 8 [1,2,0,6,5,0,0,7,4,0] [] [] t19900 = true := by
  decide +kernel
def t19899 : CertTree := (.branch false t41584 [(2,t41585),(5,t41586),(7,t41587),(9,t41588)])
theorem t19899_ok : checkTreeNode 11 72 8 [1,2,0,6,5,0,7,0,4,0] [] [] t19899 = true := by
  dsimp only [t19899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41584_ok,t41585_ok,t41586_ok,t41587_ok,t41588_ok]
  decide +kernel
def t19898 : CertTree := (.branch false t41579 [(2,t41580),(6,t41581),(7,t41582),(9,t41583)])
theorem t19898_ok : checkTreeNode 11 72 8 [1,2,0,6,5,7,0,0,4,0] [] [] t19898 = true := by
  dsimp only [t19898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41579_ok,t41580_ok,t41581_ok,t41582_ok,t41583_ok]
  decide +kernel
def t19897 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t19897_ok : checkTreeNode 11 72 8 [1,2,7,6,5,0,0,0,4,0] [] [] t19897 = true := by
  decide +kernel
def t19896 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t19896_ok : checkTreeNode 11 72 8 [1,2,0,6,5,0,0,0,4,0] [7] [] t19896 = true := by
  decide +kernel
def t7141 : CertTree := (.branch false t19914 [(2,t19915),(3,t19916),(5,t19917),(6,t19918),(9,t19919)])
theorem t7141_ok : checkTreeNode 11 72 7 [1,2,0,0,5,0,0,6,4,0] [] [] t7141 = true := by
  dsimp only [t7141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19914_ok,t19915_ok,t19916_ok,t19917_ok,t19918_ok,t19919_ok]
  decide +kernel
def t7140 : CertTree := (.branch false t19908 [(2,t19909),(3,t19910),(5,t19911),(7,t19912),(9,t19913)])
theorem t7140_ok : checkTreeNode 11 72 7 [1,2,0,0,5,0,6,0,4,0] [] [] t7140 = true := by
  dsimp only [t7140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19908_ok,t19909_ok,t19910_ok,t19911_ok,t19912_ok,t19913_ok]
  decide +kernel
def t7139 : CertTree := (.branch false t19902 [(2,t19903),(3,t19904),(6,t19905),(7,t19906),(9,t19907)])
theorem t7139_ok : checkTreeNode 11 72 7 [1,2,0,0,5,6,0,0,4,0] [] [] t7139 = true := by
  dsimp only [t7139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19902_ok,t19903_ok,t19904_ok,t19905_ok,t19906_ok,t19907_ok]
  decide +kernel
def t7138 : CertTree := (.branch false t19896 [(2,t19897),(5,t19898),(6,t19899),(7,t19900),(9,t19901)])
theorem t7138_ok : checkTreeNode 11 72 7 [1,2,0,6,5,0,0,0,4,0] [] [] t7138 = true := by
  dsimp only [t7138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19896_ok,t19897_ok,t19898_ok,t19899_ok,t19900_ok,t19901_ok]
  decide +kernel
end Pure11L72
