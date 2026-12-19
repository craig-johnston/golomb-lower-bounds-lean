import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225820 : CertTree := (.conflictDup 5 7 7 10)
theorem t225820_ok : checkTreeNode 11 72 16 [1,2,7,11,12,4,15,5,8,6] [] [] t225820 = true := by
  decide +kernel
def t225819 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t225819_ok : checkTreeNode 11 72 16 [1,2,7,11,12,4,0,5,8,6] [15] [] t225819 = true := by
  decide +kernel
def t220330 : CertTree := (.branch false t225819 [(6,t225820)])
theorem t220330_ok : checkTreeNode 11 72 15 [1,2,7,11,12,4,0,5,8,6] [] [] t220330 = true := by
  dsimp only [t220330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225819_ok,t225820_ok]
  decide +kernel
def t220329 : CertTree := (.conflictDup 0 4 7 10)
theorem t220329_ok : checkTreeNode 11 72 15 [1,2,7,14,8,4,11,5,13,6] [] [] t220329 = true := by
  decide +kernel
def t220328 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220328_ok : checkTreeNode 11 72 15 [1,2,7,0,8,4,11,5,13,6] [14] [] t220328 = true := by
  decide +kernel
def t207690 : CertTree := (.advance 8 10 t220330)
theorem t207690_ok : checkTreeNode 11 72 14 [1,2,7,11,12,4,0,5,8,6] [] [] t207690 = true := by
  dsimp only [t207690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220330_ok]
  decide +kernel
def t207689 : CertTree := (.conflictDup 5 7 8 10)
theorem t207689_ok : checkTreeNode 11 72 14 [1,2,7,0,8,4,13,5,11,6] [] [] t207689 = true := by
  decide +kernel
def t207688 : CertTree := (.conflictDup 1 4 7 10)
theorem t207688_ok : checkTreeNode 11 72 14 [1,2,7,13,8,4,0,5,11,6] [] [] t207688 = true := by
  decide +kernel
def t207687 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t207687_ok : checkTreeNode 11 72 14 [1,2,7,0,8,4,0,5,11,6] [13] [] t207687 = true := by
  decide +kernel
def t207686 : CertTree := (.branch false t220328 [(3,t220329)])
theorem t207686_ok : checkTreeNode 11 72 14 [1,2,7,0,8,4,11,5,13,6] [] [] t207686 = true := by
  dsimp only [t207686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220328_ok,t220329_ok]
  decide +kernel
def t207685 : CertTree := (.conflictDup 2 4 5 8)
theorem t207685_ok : checkTreeNode 11 72 14 [1,2,7,13,8,4,11,5,0,6] [] [] t207685 = true := by
  decide +kernel
def t207684 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207684_ok : checkTreeNode 11 72 14 [1,2,7,0,8,4,11,5,0,6] [13] [] t207684 = true := by
  decide +kernel
def t207683 : CertTree := (.conflictDup 2 4 8 10)
theorem t207683_ok : checkTreeNode 11 72 14 [1,2,6,13,10,4,11,5,12,7] [] [] t207683 = true := by
  decide +kernel
def t207682 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207682_ok : checkTreeNode 11 72 14 [1,2,6,0,10,4,11,5,12,7] [13] [] t207682 = true := by
  decide +kernel
def t183445 : CertTree := (.conflictDup 0 4 5 8)
theorem t183445_ok : checkTreeNode 11 72 13 [1,2,7,11,0,4,12,5,8,6] [] [] t183445 = true := by
  decide +kernel
def t183444 : CertTree := (.advance 7 9 t207690)
theorem t183444_ok : checkTreeNode 11 72 13 [1,2,7,11,12,4,0,5,8,6] [] [] t183444 = true := by
  dsimp only [t183444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207690_ok]
  decide +kernel
def t183443 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t183443_ok : checkTreeNode 11 72 13 [1,2,7,11,0,4,0,5,8,6] [12] [] t183443 = true := by
  decide +kernel
def t183442 : CertTree := (.branch false t207687 [(3,t207688),(6,t207689)])
theorem t183442_ok : checkTreeNode 11 72 13 [1,2,7,0,8,4,0,5,11,6] [] [] t183442 = true := by
  dsimp only [t183442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207687_ok,t207688_ok,t207689_ok]
  decide +kernel
def t183441 : CertTree := (.branch false t207684 [(3,t207685),(8,t207686)])
theorem t183441_ok : checkTreeNode 11 72 13 [1,2,7,0,8,4,11,5,0,6] [] [] t183441 = true := by
  dsimp only [t183441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207684_ok,t207685_ok,t207686_ok]
  decide +kernel
def t183440 : CertTree := (.conflictDup 5 7 7 9)
theorem t183440_ok : checkTreeNode 11 72 13 [1,2,6,0,10,4,12,5,11,7] [] [] t183440 = true := by
  decide +kernel
def t183439 : CertTree := (.conflictDup 2 4 8 10)
theorem t183439_ok : checkTreeNode 11 72 13 [1,2,6,12,10,4,0,5,11,7] [] [] t183439 = true := by
  decide +kernel
def t183438 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t183438_ok : checkTreeNode 11 72 13 [1,2,6,0,10,4,0,5,11,7] [12] [] t183438 = true := by
  decide +kernel
def t183437 : CertTree := (.branch false t207682 [(3,t207683)])
theorem t183437_ok : checkTreeNode 11 72 13 [1,2,6,0,10,4,11,5,12,7] [] [] t183437 = true := by
  dsimp only [t183437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207682_ok,t207683_ok]
  decide +kernel
def t183436 : CertTree := (.conflictDup 1 4 5 8)
theorem t183436_ok : checkTreeNode 11 72 13 [1,2,6,12,10,4,11,5,0,7] [] [] t183436 = true := by
  decide +kernel
def t183435 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183435_ok : checkTreeNode 11 72 13 [1,2,6,0,10,4,11,5,0,7] [12] [] t183435 = true := by
  decide +kernel
def t150929 : CertTree := (.dual 10000 [(1667,p 0x1a48841842082102),(1666,p 0x6922106)] [])
theorem t150929_ok : checkTreeNode 11 72 12 [1,2,7,0,0,4,11,5,8,6] [] [] t150929 = true := by
  decide +kernel
def t150928 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t150928_ok : checkTreeNode 11 72 12 [1,2,7,0,11,4,0,5,8,6] [] [] t150928 = true := by
  decide +kernel
def t150927 : CertTree := (.branch false t183443 [(4,t183444),(6,t183445)])
theorem t150927_ok : checkTreeNode 11 72 12 [1,2,7,11,0,4,0,5,8,6] [] [] t150927 = true := by
  dsimp only [t150927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183443_ok,t183444_ok,t183445_ok]
  decide +kernel
def t150926 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t150926_ok : checkTreeNode 11 72 12 [1,2,7,0,0,4,0,5,8,6] [11] [] t150926 = true := by
  decide +kernel
def t150925 : CertTree := (.advance 4 6 t183442)
theorem t150925_ok : checkTreeNode 11 72 12 [1,2,7,0,8,4,0,5,11,6] [] [] t150925 = true := by
  dsimp only [t150925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183442_ok]
  decide +kernel
def t150924 : CertTree := (.advance 4 6 t183441)
theorem t150924_ok : checkTreeNode 11 72 12 [1,2,7,0,8,4,11,5,0,6] [] [] t150924 = true := by
  dsimp only [t150924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183441_ok]
  decide +kernel
def t150923 : CertTree := (.dual 10003 [(1429,p 0x2a52504c839841ca),(2857,p 0x4a52)] [])
theorem t150923_ok : checkTreeNode 11 72 12 [1,2,7,11,8,4,0,5,0,6] [] [] t150923 = true := by
  decide +kernel
def t150922 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t150922_ok : checkTreeNode 11 72 12 [1,2,7,0,8,4,0,5,0,6] [11] [] t150922 = true := by
  decide +kernel
def t150921 : CertTree := (.conflictDup 5 7 7 9)
theorem t150921_ok : checkTreeNode 11 72 12 [1,2,6,0,0,4,11,5,10,7] [] [] t150921 = true := by
  decide +kernel
def t150920 : CertTree := (.conflictDup 4 6 7 9)
theorem t150920_ok : checkTreeNode 11 72 12 [1,2,6,0,11,4,0,5,10,7] [] [] t150920 = true := by
  decide +kernel
def t150919 : CertTree := (.conflictDup 2 4 8 10)
theorem t150919_ok : checkTreeNode 11 72 12 [1,2,6,11,0,4,0,5,10,7] [] [] t150919 = true := by
  decide +kernel
def t150918 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t150918_ok : checkTreeNode 11 72 12 [1,2,6,0,0,4,0,5,10,7] [11] [] t150918 = true := by
  decide +kernel
def t150917 : CertTree := (.branch false t183438 [(3,t183439),(6,t183440)])
theorem t150917_ok : checkTreeNode 11 72 12 [1,2,6,0,10,4,0,5,11,7] [] [] t150917 = true := by
  dsimp only [t150917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183438_ok,t183439_ok,t183440_ok]
  decide +kernel
def t150916 : CertTree := (.branch false t183435 [(3,t183436),(8,t183437)])
theorem t150916_ok : checkTreeNode 11 72 12 [1,2,6,0,10,4,11,5,0,7] [] [] t150916 = true := by
  dsimp only [t150916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183435_ok,t183436_ok,t183437_ok]
  decide +kernel
def t150915 : CertTree := (.dual 4 [(1,p 0x1525282241cc)] [])
theorem t150915_ok : checkTreeNode 11 72 12 [1,2,6,11,10,4,0,5,0,7] [] [] t150915 = true := by
  decide +kernel
def t150914 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t150914_ok : checkTreeNode 11 72 12 [1,2,6,0,10,4,0,5,0,7] [11] [] t150914 = true := by
  decide +kernel
def t112207 : CertTree := (.conflictDup 4 6 7 9)
theorem t112207_ok : checkTreeNode 11 72 11 [1,2,0,8,10,4,7,5,9,6] [] [] t112207 = true := by
  decide +kernel
def t112206 : CertTree := (.conflictDup 1 4 7 10)
theorem t112206_ok : checkTreeNode 11 72 11 [1,2,10,8,0,4,7,5,9,6] [] [] t112206 = true := by
  decide +kernel
def t112205 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112205_ok : checkTreeNode 11 72 11 [1,2,0,8,0,4,7,5,9,6] [10] [] t112205 = true := by
  decide +kernel
def t112204 : CertTree := (.conflictDup 5 8 8 10)
theorem t112204_ok : checkTreeNode 11 72 11 [1,2,0,8,9,4,7,5,10,6] [] [] t112204 = true := by
  decide +kernel
def t112203 : CertTree := (.conflictDup 1 3 6 8)
theorem t112203_ok : checkTreeNode 11 72 11 [1,2,10,8,9,4,7,5,0,6] [] [] t112203 = true := by
  decide +kernel
def t112202 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112202_ok : checkTreeNode 11 72 11 [1,2,0,8,9,4,7,5,0,6] [10] [] t112202 = true := by
  decide +kernel
def t112201 : CertTree := (.conflictDup 5 7 8 10)
theorem t112201_ok : checkTreeNode 11 72 11 [1,2,0,9,7,4,10,5,8,6] [] [] t112201 = true := by
  decide +kernel
def t112200 : CertTree := (.conflictDup 2 4 7 10)
theorem t112200_ok : checkTreeNode 11 72 11 [1,2,10,9,7,4,0,5,8,6] [] [] t112200 = true := by
  decide +kernel
def t112199 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t112199_ok : checkTreeNode 11 72 11 [1,2,0,9,7,4,0,5,8,6] [10] [] t112199 = true := by
  decide +kernel
def t112198 : CertTree := (.conflictDup 3 5 8 10)
theorem t112198_ok : checkTreeNode 11 72 11 [1,2,0,9,7,4,8,5,10,6] [] [] t112198 = true := by
  decide +kernel
def t112197 : CertTree := (.conflictDup 0 3 6 8)
theorem t112197_ok : checkTreeNode 11 72 11 [1,2,10,9,7,4,8,5,0,6] [] [] t112197 = true := by
  decide +kernel
def t112196 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112196_ok : checkTreeNode 11 72 11 [1,2,0,9,7,4,8,5,0,6] [10] [] t112196 = true := by
  decide +kernel
def t112195 : CertTree := (.conflictDup 3 5 7 9)
theorem t112195_ok : checkTreeNode 11 72 11 [1,2,0,8,7,4,9,5,10,6] [] [] t112195 = true := by
  decide +kernel
def t112194 : CertTree := (.conflictDup 2 4 5 8)
theorem t112194_ok : checkTreeNode 11 72 11 [1,2,10,8,7,4,9,5,0,6] [] [] t112194 = true := by
  decide +kernel
def t112193 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112193_ok : checkTreeNode 11 72 11 [1,2,0,8,7,4,9,5,0,6] [10] [] t112193 = true := by
  decide +kernel
def t112192 : CertTree := (.conflictDup 4 6 7 9)
theorem t112192_ok : checkTreeNode 11 72 11 [1,2,0,7,10,4,8,5,9,6] [] [] t112192 = true := by
  decide +kernel
def t112191 : CertTree := (.conflictDup 0 4 7 10)
theorem t112191_ok : checkTreeNode 11 72 11 [1,2,10,7,0,4,8,5,9,6] [] [] t112191 = true := by
  decide +kernel
def t112190 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112190_ok : checkTreeNode 11 72 11 [1,2,0,7,0,4,8,5,9,6] [10] [] t112190 = true := by
  decide +kernel
def t112189 : CertTree := (.conflictDup 4 7 7 10)
theorem t112189_ok : checkTreeNode 11 72 11 [1,2,0,7,8,4,9,5,10,6] [] [] t112189 = true := by
  decide +kernel
def t112188 : CertTree := (.conflictDup 0 3 5 7)
theorem t112188_ok : checkTreeNode 11 72 11 [1,2,10,7,8,4,9,5,0,6] [] [] t112188 = true := by
  decide +kernel
def t112187 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112187_ok : checkTreeNode 11 72 11 [1,2,0,7,8,4,9,5,0,6] [10] [] t112187 = true := by
  decide +kernel
def t112186 : CertTree := (.branch false t150926 [(3,t150927),(4,t150928),(6,t150929)])
theorem t112186_ok : checkTreeNode 11 72 11 [1,2,7,0,0,4,0,5,8,6] [] [] t112186 = true := by
  dsimp only [t112186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150926_ok,t150927_ok,t150928_ok,t150929_ok]
  decide +kernel
def t112185 : CertTree := (.branch false t150922 [(3,t150923),(6,t150924),(8,t150925)])
theorem t112185_ok : checkTreeNode 11 72 11 [1,2,7,0,8,4,0,5,0,6] [] [] t112185 = true := by
  dsimp only [t112185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150922_ok,t150923_ok,t150924_ok,t150925_ok]
  decide +kernel
def t112184 : CertTree := (.conflictDup 3 6 6 9)
theorem t112184_ok : checkTreeNode 11 72 11 [1,2,0,9,8,4,10,5,6,7] [] [] t112184 = true := by
  decide +kernel
def t112183 : CertTree := (.conflictDup 0 3 8 10)
theorem t112183_ok : checkTreeNode 11 72 11 [1,2,10,9,8,4,0,5,6,7] [] [] t112183 = true := by
  decide +kernel
def t112182 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t112182_ok : checkTreeNode 11 72 11 [1,2,0,9,8,4,0,5,6,7] [10] [] t112182 = true := by
  decide +kernel
def t112181 : CertTree := (.conflictDup 5 7 8 10)
theorem t112181_ok : checkTreeNode 11 72 11 [1,2,0,7,9,4,10,5,6,8] [] [] t112181 = true := by
  decide +kernel
def t112180 : CertTree := (.conflictDup 1 4 7 10)
theorem t112180_ok : checkTreeNode 11 72 11 [1,2,10,7,9,4,0,5,6,8] [] [] t112180 = true := by
  decide +kernel
def t112179 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t112179_ok : checkTreeNode 11 72 11 [1,2,0,7,9,4,0,5,6,8] [10] [] t112179 = true := by
  decide +kernel
def t112178 : CertTree := (.conflictDup 3 5 8 10)
theorem t112178_ok : checkTreeNode 11 72 11 [1,2,0,6,10,4,8,5,9,7] [] [] t112178 = true := by
  decide +kernel
def t112177 : CertTree := (.conflictDup 2 4 8 10)
theorem t112177_ok : checkTreeNode 11 72 11 [1,2,10,6,0,4,8,5,9,7] [] [] t112177 = true := by
  decide +kernel
def t112176 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112176_ok : checkTreeNode 11 72 11 [1,2,0,6,0,4,8,5,9,7] [10] [] t112176 = true := by
  decide +kernel
def t112175 : CertTree := (.conflictDup 3 6 7 10)
theorem t112175_ok : checkTreeNode 11 72 11 [1,2,0,6,10,4,9,5,7,8] [] [] t112175 = true := by
  decide +kernel
def t112174 : CertTree := (.conflictDup 1 3 7 9)
theorem t112174_ok : checkTreeNode 11 72 11 [1,2,10,6,0,4,9,5,7,8] [] [] t112174 = true := by
  decide +kernel
def t112173 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112173_ok : checkTreeNode 11 72 11 [1,2,0,6,0,4,9,5,7,8] [10] [] t112173 = true := by
  decide +kernel
def t112172 : CertTree := (.branch false t150918 [(3,t150919),(4,t150920),(6,t150921)])
theorem t112172_ok : checkTreeNode 11 72 11 [1,2,6,0,0,4,0,5,10,7] [] [] t112172 = true := by
  dsimp only [t112172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150918_ok,t150919_ok,t150920_ok,t150921_ok]
  decide +kernel
def t112171 : CertTree := (.dual 5 [(1,p 0x1525281a48841842082102),(1,p 0x1325281a2108)] [])
theorem t112171_ok : checkTreeNode 11 72 11 [1,2,6,0,0,4,10,5,0,7] [] [] t112171 = true := by
  decide +kernel
def t112170 : CertTree := (.branch false t150914 [(3,t150915),(6,t150916),(8,t150917)])
theorem t112170_ok : checkTreeNode 11 72 11 [1,2,6,0,10,4,0,5,0,7] [] [] t112170 = true := by
  dsimp only [t112170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150914_ok,t150915_ok,t150916_ok,t150917_ok]
  decide +kernel
def t112169 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948)] [])
theorem t112169_ok : checkTreeNode 11 72 11 [1,2,6,10,0,4,0,5,0,7] [] [] t112169 = true := by
  decide +kernel
def t112168 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t112168_ok : checkTreeNode 11 72 11 [1,2,6,0,0,4,0,5,0,7] [10] [] t112168 = true := by
  decide +kernel
def t72731 : CertTree := (.conflictDup 5 7 8 10)
theorem t72731_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,9,5,7,6] [] [] t72731 = true := by
  decide +kernel
def t72730 : CertTree := (.conflictDup 4 6 8 10)
theorem t72730_ok : checkTreeNode 11 72 10 [1,2,0,8,9,4,0,5,7,6] [] [] t72730 = true := by
  decide +kernel
def t72729 : CertTree := (.conflictDup 0 3 7 9)
theorem t72729_ok : checkTreeNode 11 72 10 [1,2,9,8,0,4,0,5,7,6] [] [] t72729 = true := by
  decide +kernel
def t72728 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72728_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,0,5,7,6] [9] [] t72728 = true := by
  decide +kernel
def t72727 : CertTree := (.conflictDup 5 7 8 10)
theorem t72727_ok : checkTreeNode 11 72 10 [1,2,8,0,0,4,9,5,7,6] [] [] t72727 = true := by
  decide +kernel
def t72726 : CertTree := (.conflictDup 4 6 8 10)
theorem t72726_ok : checkTreeNode 11 72 10 [1,2,8,0,9,4,0,5,7,6] [] [] t72726 = true := by
  decide +kernel
def t72725 : CertTree := (.dual 10000 [(1667,p 0x1120e61a2948),(1666,p 0xf1ce61a2948)] [])
theorem t72725_ok : checkTreeNode 11 72 10 [1,2,8,9,0,4,0,5,7,6] [] [] t72725 = true := by
  decide +kernel
def t72724 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t72724_ok : checkTreeNode 11 72 10 [1,2,8,0,0,4,0,5,7,6] [9] [] t72724 = true := by
  decide +kernel
def t72723 : CertTree := (.branch false t112205 [(2,t112206),(4,t112207)])
theorem t72723_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,7,5,9,6] [] [] t72723 = true := by
  dsimp only [t72723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112205_ok,t112206_ok,t112207_ok]
  decide +kernel
def t72722 : CertTree := (.branch false t112202 [(2,t112203),(8,t112204)])
theorem t72722_ok : checkTreeNode 11 72 10 [1,2,0,8,9,4,7,5,0,6] [] [] t72722 = true := by
  dsimp only [t72722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112202_ok,t112203_ok,t112204_ok]
  decide +kernel
def t72721 : CertTree := (.conflictDup 0 3 6 8)
theorem t72721_ok : checkTreeNode 11 72 10 [1,2,9,8,0,4,7,5,0,6] [] [] t72721 = true := by
  decide +kernel
def t72720 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t72720_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,7,5,0,6] [9] [] t72720 = true := by
  decide +kernel
def t72719 : CertTree := (.conflictDup 6 8 8 10)
theorem t72719_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,9,5,8,6] [] [] t72719 = true := by
  decide +kernel
def t72718 : CertTree := (.branch false t112199 [(2,t112200),(6,t112201)])
theorem t72718_ok : checkTreeNode 11 72 10 [1,2,0,9,7,4,0,5,8,6] [] [] t72718 = true := by
  dsimp only [t72718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112199_ok,t112200_ok,t112201_ok]
  decide +kernel
def t72717 : CertTree := (.conflictDup 1 3 4 6)
theorem t72717_ok : checkTreeNode 11 72 10 [1,2,9,0,7,4,0,5,8,6] [] [] t72717 = true := by
  decide +kernel
def t72716 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72716_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,0,5,8,6] [9] [] t72716 = true := by
  decide +kernel
def t72715 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t72715_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,8,5,9,6] [] [] t72715 = true := by
  decide +kernel
def t72714 : CertTree := (.branch false t112196 [(2,t112197),(8,t112198)])
theorem t72714_ok : checkTreeNode 11 72 10 [1,2,0,9,7,4,8,5,0,6] [] [] t72714 = true := by
  dsimp only [t72714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112196_ok,t112197_ok,t112198_ok]
  decide +kernel
def t72713 : CertTree := (.conflictDup 0 3 5 7)
theorem t72713_ok : checkTreeNode 11 72 10 [1,2,9,0,7,4,8,5,0,6] [] [] t72713 = true := by
  decide +kernel
def t72712 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72712_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,8,5,0,6] [9] [] t72712 = true := by
  decide +kernel
def t72711 : CertTree := (.conflictDup 3 5 8 10)
theorem t72711_ok : checkTreeNode 11 72 10 [1,2,0,8,7,4,0,5,9,6] [] [] t72711 = true := by
  decide +kernel
def t72710 : CertTree := (.branch false t112193 [(2,t112194),(8,t112195)])
theorem t72710_ok : checkTreeNode 11 72 10 [1,2,0,8,7,4,9,5,0,6] [] [] t72710 = true := by
  dsimp only [t72710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112193_ok,t112194_ok,t112195_ok]
  decide +kernel
def t72709 : CertTree := (.conflictDup 1 3 4 6)
theorem t72709_ok : checkTreeNode 11 72 10 [1,2,9,8,7,4,0,5,0,6] [] [] t72709 = true := by
  decide +kernel
def t72708 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72708_ok : checkTreeNode 11 72 10 [1,2,0,8,7,4,0,5,0,6] [9] [] t72708 = true := by
  decide +kernel
def t72707 : CertTree := (.conflictDup 6 8 8 10)
theorem t72707_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,9,5,8,6] [] [] t72707 = true := by
  decide +kernel
def t72706 : CertTree := (.conflictDup 4 6 7 9)
theorem t72706_ok : checkTreeNode 11 72 10 [1,2,0,7,9,4,0,5,8,6] [] [] t72706 = true := by
  decide +kernel
def t72705 : CertTree := (.conflictDup 0 4 7 10)
theorem t72705_ok : checkTreeNode 11 72 10 [1,2,9,7,0,4,0,5,8,6] [] [] t72705 = true := by
  decide +kernel
def t72704 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72704_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,0,5,8,6] [9] [] t72704 = true := by
  decide +kernel
def t72703 : CertTree := (.branch false t112190 [(2,t112191),(4,t112192)])
theorem t72703_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,8,5,9,6] [] [] t72703 = true := by
  dsimp only [t72703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112190_ok,t112191_ok,t112192_ok]
  decide +kernel
def t72702 : CertTree := (.conflictDup 4 6 6 8)
theorem t72702_ok : checkTreeNode 11 72 10 [1,2,0,7,9,4,8,5,0,6] [] [] t72702 = true := by
  decide +kernel
def t72701 : CertTree := (.conflictDup 0 3 5 7)
theorem t72701_ok : checkTreeNode 11 72 10 [1,2,9,7,0,4,8,5,0,6] [] [] t72701 = true := by
  decide +kernel
def t72700 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t72700_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,8,5,0,6] [9] [] t72700 = true := by
  decide +kernel
def t72699 : CertTree := (.conflictDup 3 5 8 10)
theorem t72699_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,0,5,9,6] [] [] t72699 = true := by
  decide +kernel
def t72698 : CertTree := (.branch false t112187 [(2,t112188),(8,t112189)])
theorem t72698_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,9,5,0,6] [] [] t72698 = true := by
  dsimp only [t72698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112187_ok,t112188_ok,t112189_ok]
  decide +kernel
def t72697 : CertTree := (.conflictDup 0 3 4 6)
theorem t72697_ok : checkTreeNode 11 72 10 [1,2,9,7,8,4,0,5,0,6] [] [] t72697 = true := by
  decide +kernel
def t72696 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72696_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,0,5,0,6] [9] [] t72696 = true := by
  decide +kernel
def t72695 : CertTree := (.advance 0 3 t112186)
theorem t72695_ok : checkTreeNode 11 72 10 [1,2,7,0,0,4,0,5,8,6] [] [] t72695 = true := by
  dsimp only [t72695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112186_ok]
  decide +kernel
def t72694 : CertTree := (.advance 0 3 t112185)
theorem t72694_ok : checkTreeNode 11 72 10 [1,2,7,0,8,4,0,5,0,6] [] [] t72694 = true := by
  dsimp only [t72694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112185_ok]
  decide +kernel
def t72693 : CertTree := (.conflictDup 5 7 8 10)
theorem t72693_ok : checkTreeNode 11 72 10 [1,2,0,0,8,4,9,5,6,7] [] [] t72693 = true := by
  decide +kernel
def t72692 : CertTree := (.branch false t112182 [(2,t112183),(6,t112184)])
theorem t72692_ok : checkTreeNode 11 72 10 [1,2,0,9,8,4,0,5,6,7] [] [] t72692 = true := by
  dsimp only [t72692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112182_ok,t112183_ok,t112184_ok]
  decide +kernel
def t72691 : CertTree := (.conflictDup 1 3 7 9)
theorem t72691_ok : checkTreeNode 11 72 10 [1,2,9,0,8,4,0,5,6,7] [] [] t72691 = true := by
  decide +kernel
def t72690 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72690_ok : checkTreeNode 11 72 10 [1,2,0,0,8,4,0,5,6,7] [9] [] t72690 = true := by
  decide +kernel
def t72689 : CertTree := (.conflictDup 5 7 8 10)
theorem t72689_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,9,5,6,7] [] [] t72689 = true := by
  decide +kernel
def t72688 : CertTree := (.conflictDup 4 6 8 10)
theorem t72688_ok : checkTreeNode 11 72 10 [1,2,0,8,9,4,0,5,6,7] [] [] t72688 = true := by
  decide +kernel
def t72687 : CertTree := (.conflictDup 1 3 7 9)
theorem t72687_ok : checkTreeNode 11 72 10 [1,2,9,8,0,4,0,5,6,7] [] [] t72687 = true := by
  decide +kernel
def t72686 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72686_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,0,5,6,7] [9] [] t72686 = true := by
  decide +kernel
def t72685 : CertTree := (.conflictDup 6 8 8 10)
theorem t72685_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,9,5,6,8] [] [] t72685 = true := by
  decide +kernel
def t72684 : CertTree := (.branch false t112179 [(2,t112180),(6,t112181)])
theorem t72684_ok : checkTreeNode 11 72 10 [1,2,0,7,9,4,0,5,6,8] [] [] t72684 = true := by
  dsimp only [t72684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112179_ok,t112180_ok,t112181_ok]
  decide +kernel
def t72683 : CertTree := (.conflictDup 0 4 7 10)
theorem t72683_ok : checkTreeNode 11 72 10 [1,2,9,7,0,4,0,5,6,8] [] [] t72683 = true := by
  decide +kernel
def t72682 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72682_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,0,5,6,8] [9] [] t72682 = true := by
  decide +kernel
def t72681 : CertTree := (.conflictDup 3 5 8 10)
theorem t72681_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,0,5,6,9] [] [] t72681 = true := by
  decide +kernel
def t72680 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t72680_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,9,5,6,0] [] [] t72680 = true := by
  decide +kernel
def t72679 : CertTree := (.conflictDup 1 3 7 9)
theorem t72679_ok : checkTreeNode 11 72 10 [1,2,9,7,8,4,0,5,6,0] [] [] t72679 = true := by
  decide +kernel
def t72678 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t72678_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,0,5,6,0] [9] [] t72678 = true := by
  decide +kernel
def t72677 : CertTree := (.conflictDup 5 7 7 9)
theorem t72677_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,9,5,8,7] [] [] t72677 = true := by
  decide +kernel
def t72676 : CertTree := (.conflictDup 3 5 8 10)
theorem t72676_ok : checkTreeNode 11 72 10 [1,2,0,9,6,4,0,5,8,7] [] [] t72676 = true := by
  decide +kernel
def t72675 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t72675_ok : checkTreeNode 11 72 10 [1,2,9,0,6,4,0,5,8,7] [] [] t72675 = true := by
  decide +kernel
def t72674 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72674_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,0,5,8,7] [9] [] t72674 = true := by
  decide +kernel
def t72673 : CertTree := (.conflictDup 3 5 7 9)
theorem t72673_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,0,5,9,7] [] [] t72673 = true := by
  decide +kernel
def t72672 : CertTree := (.conflictDup 3 5 6 8)
theorem t72672_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,9,5,0,7] [] [] t72672 = true := by
  decide +kernel
def t72671 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t72671_ok : checkTreeNode 11 72 10 [1,2,9,8,6,4,0,5,0,7] [] [] t72671 = true := by
  decide +kernel
def t72670 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72670_ok : checkTreeNode 11 72 10 [1,2,0,8,6,4,0,5,0,7] [9] [] t72670 = true := by
  decide +kernel
def t72669 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t72669_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,9,5,7,8] [] [] t72669 = true := by
  decide +kernel
def t72668 : CertTree := (.conflictDup 3 5 8 10)
theorem t72668_ok : checkTreeNode 11 72 10 [1,2,0,9,6,4,0,5,7,8] [] [] t72668 = true := by
  decide +kernel
def t72667 : CertTree := (.conflictDup 0 3 7 9)
theorem t72667_ok : checkTreeNode 11 72 10 [1,2,9,0,6,4,0,5,7,8] [] [] t72667 = true := by
  decide +kernel
def t72666 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72666_ok : checkTreeNode 11 72 10 [1,2,0,0,6,4,0,5,7,8] [9] [] t72666 = true := by
  decide +kernel
def t72665 : CertTree := (.conflictDup 5 7 7 9)
theorem t72665_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,9,5,8,7] [] [] t72665 = true := by
  decide +kernel
def t72664 : CertTree := (.conflictDup 3 5 8 10)
theorem t72664_ok : checkTreeNode 11 72 10 [1,2,0,6,9,4,0,5,8,7] [] [] t72664 = true := by
  decide +kernel
def t72663 : CertTree := (.conflictDup 2 4 8 10)
theorem t72663_ok : checkTreeNode 11 72 10 [1,2,9,6,0,4,0,5,8,7] [] [] t72663 = true := by
  decide +kernel
def t72662 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72662_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,0,5,8,7] [9] [] t72662 = true := by
  decide +kernel
def t72661 : CertTree := (.branch false t112176 [(2,t112177),(4,t112178)])
theorem t72661_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,8,5,9,7] [] [] t72661 = true := by
  dsimp only [t72661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112176_ok,t112177_ok,t112178_ok]
  decide +kernel
def t72660 : CertTree := (.conflictDup 4 6 6 8)
theorem t72660_ok : checkTreeNode 11 72 10 [1,2,0,6,9,4,8,5,0,7] [] [] t72660 = true := by
  decide +kernel
def t72659 : CertTree := (.conflictDup 1 4 5 8)
theorem t72659_ok : checkTreeNode 11 72 10 [1,2,9,6,0,4,8,5,0,7] [] [] t72659 = true := by
  decide +kernel
def t72658 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t72658_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,8,5,0,7] [9] [] t72658 = true := by
  decide +kernel
def t72657 : CertTree := (.conflictDup 3 5 7 9)
theorem t72657_ok : checkTreeNode 11 72 10 [1,2,0,6,8,4,0,5,9,7] [] [] t72657 = true := by
  decide +kernel
def t72656 : CertTree := (.conflictDup 3 5 6 8)
theorem t72656_ok : checkTreeNode 11 72 10 [1,2,0,6,8,4,9,5,0,7] [] [] t72656 = true := by
  decide +kernel
def t72655 : CertTree := (.conflictDup 0 3 4 6)
theorem t72655_ok : checkTreeNode 11 72 10 [1,2,9,6,8,4,0,5,0,7] [] [] t72655 = true := by
  decide +kernel
def t72654 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72654_ok : checkTreeNode 11 72 10 [1,2,0,6,8,4,0,5,0,7] [9] [] t72654 = true := by
  decide +kernel
def t72653 : CertTree := (.branch false t112173 [(2,t112174),(4,t112175)])
theorem t72653_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,9,5,7,8] [] [] t72653 = true := by
  dsimp only [t72653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112173_ok,t112174_ok,t112175_ok]
  decide +kernel
def t72652 : CertTree := (.conflictDup 3 5 8 10)
theorem t72652_ok : checkTreeNode 11 72 10 [1,2,0,6,9,4,0,5,7,8] [] [] t72652 = true := by
  decide +kernel
def t72651 : CertTree := (.conflictDup 2 4 8 10)
theorem t72651_ok : checkTreeNode 11 72 10 [1,2,9,6,0,4,0,5,7,8] [] [] t72651 = true := by
  decide +kernel
def t72650 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72650_ok : checkTreeNode 11 72 10 [1,2,0,6,0,4,0,5,7,8] [9] [] t72650 = true := by
  decide +kernel
def t72649 : CertTree := (.branch false t112168 [(3,t112169),(4,t112170),(6,t112171),(8,t112172)])
theorem t72649_ok : checkTreeNode 11 72 10 [1,2,6,0,0,4,0,5,0,7] [] [] t72649 = true := by
  dsimp only [t72649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112168_ok,t112169_ok,t112170_ok,t112171_ok,t112172_ok]
  decide +kernel
def t40466 : CertTree := (.conflictDup 6 8 8 10)
theorem t40466_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,8,5,7,6] [] [] t40466 = true := by
  decide +kernel
def t40465 : CertTree := (.conflictDup 4 6 7 9)
theorem t40465_ok : checkTreeNode 11 72 9 [1,2,0,0,8,4,0,5,7,6] [] [] t40465 = true := by
  decide +kernel
def t40464 : CertTree := (.branch false t72728 [(2,t72729),(4,t72730),(6,t72731)])
theorem t40464_ok : checkTreeNode 11 72 9 [1,2,0,8,0,4,0,5,7,6] [] [] t40464 = true := by
  dsimp only [t40464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72728_ok,t72729_ok,t72730_ok,t72731_ok]
  decide +kernel
def t40463 : CertTree := (.branch false t72724 [(3,t72725),(4,t72726),(6,t72727)])
theorem t40463_ok : checkTreeNode 11 72 9 [1,2,8,0,0,4,0,5,7,6] [] [] t40463 = true := by
  dsimp only [t40463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72724_ok,t72725_ok,t72726_ok,t72727_ok]
  decide +kernel
def t40462 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t40462_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,0,5,7,6] [8] [] t40462 = true := by
  decide +kernel
def t40461 : CertTree := (.dual 6 [(1,p 0x44d24418820c2)] [])
theorem t40461_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,7,5,8,6] [] [] t40461 = true := by
  decide +kernel
def t40460 : CertTree := (.conflictDup 4 6 6 8)
theorem t40460_ok : checkTreeNode 11 72 9 [1,2,0,0,8,4,7,5,0,6] [] [] t40460 = true := by
  decide +kernel
def t40459 : CertTree := (.branch false t72720 [(2,t72721),(4,t72722),(8,t72723)])
theorem t40459_ok : checkTreeNode 11 72 9 [1,2,0,8,0,4,7,5,0,6] [] [] t40459 = true := by
  dsimp only [t40459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72720_ok,t72721_ok,t72722_ok,t72723_ok]
  decide +kernel
def t40458 : CertTree := (.conflictDup 0 3 5 7)
theorem t40458_ok : checkTreeNode 11 72 9 [1,2,8,0,0,4,7,5,0,6] [] [] t40458 = true := by
  decide +kernel
def t40457 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t40457_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,7,5,0,6] [8] [] t40457 = true := by
  decide +kernel
def t40456 : CertTree := (.branch false t72716 [(2,t72717),(3,t72718),(6,t72719)])
theorem t40456_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,0,5,8,6] [] [] t40456 = true := by
  dsimp only [t40456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72716_ok,t72717_ok,t72718_ok,t72719_ok]
  decide +kernel
def t40455 : CertTree := (.branch false t72712 [(2,t72713),(3,t72714),(8,t72715)])
theorem t40455_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,8,5,0,6] [] [] t40455 = true := by
  dsimp only [t40455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72712_ok,t72713_ok,t72714_ok,t72715_ok]
  decide +kernel
def t40454 : CertTree := (.branch false t72708 [(2,t72709),(6,t72710),(8,t72711)])
theorem t40454_ok : checkTreeNode 11 72 9 [1,2,0,8,7,4,0,5,0,6] [] [] t40454 = true := by
  dsimp only [t40454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72708_ok,t72709_ok,t72710_ok,t72711_ok]
  decide +kernel
def t40453 : CertTree := (.conflictDup 0 3 4 6)
theorem t40453_ok : checkTreeNode 11 72 9 [1,2,8,0,7,4,0,5,0,6] [] [] t40453 = true := by
  decide +kernel
def t40452 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t40452_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,0,5,0,6] [8] [] t40452 = true := by
  decide +kernel
def t40451 : CertTree := (.branch false t72704 [(2,t72705),(4,t72706),(6,t72707)])
theorem t40451_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,0,5,8,6] [] [] t40451 = true := by
  dsimp only [t40451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72704_ok,t72705_ok,t72706_ok,t72707_ok]
  decide +kernel
def t40450 : CertTree := (.branch false t72700 [(2,t72701),(4,t72702),(8,t72703)])
theorem t40450_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,8,5,0,6] [] [] t40450 = true := by
  dsimp only [t40450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72700_ok,t72701_ok,t72702_ok,t72703_ok]
  decide +kernel
def t40449 : CertTree := (.branch false t72696 [(2,t72697),(6,t72698),(8,t72699)])
theorem t40449_ok : checkTreeNode 11 72 9 [1,2,0,7,8,4,0,5,0,6] [] [] t40449 = true := by
  dsimp only [t40449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72696_ok,t72697_ok,t72698_ok,t72699_ok]
  decide +kernel
def t40448 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t40448_ok : checkTreeNode 11 72 9 [1,2,8,7,0,4,0,5,0,6] [] [] t40448 = true := by
  decide +kernel
def t40447 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t40447_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,0,5,0,6] [8] [] t40447 = true := by
  decide +kernel
def t40446 : CertTree := (.advance 1 3 t72695)
theorem t40446_ok : checkTreeNode 11 72 9 [1,2,7,0,0,4,0,5,8,6] [] [] t40446 = true := by
  dsimp only [t40446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72695_ok]
  decide +kernel
def t40445 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t40445_ok : checkTreeNode 11 72 9 [1,2,7,0,0,4,8,5,0,6] [] [] t40445 = true := by
  decide +kernel
def t40444 : CertTree := (.advance 1 3 t72694)
theorem t40444_ok : checkTreeNode 11 72 9 [1,2,7,0,8,4,0,5,0,6] [] [] t40444 = true := by
  dsimp only [t40444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72694_ok]
  decide +kernel
def t40443 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t40443_ok : checkTreeNode 11 72 9 [1,2,7,8,0,4,0,5,0,6] [] [] t40443 = true := by
  decide +kernel
def t40442 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t40442_ok : checkTreeNode 11 72 9 [1,2,7,0,0,4,0,5,0,6] [8] [] t40442 = true := by
  decide +kernel
def t40441 : CertTree := (.conflictDup 6 8 8 10)
theorem t40441_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,8,5,6,7] [] [] t40441 = true := by
  decide +kernel
def t40440 : CertTree := (.branch false t72690 [(2,t72691),(3,t72692),(6,t72693)])
theorem t40440_ok : checkTreeNode 11 72 9 [1,2,0,0,8,4,0,5,6,7] [] [] t40440 = true := by
  dsimp only [t40440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72690_ok,t72691_ok,t72692_ok,t72693_ok]
  decide +kernel
def t40439 : CertTree := (.branch false t72686 [(2,t72687),(4,t72688),(6,t72689)])
theorem t40439_ok : checkTreeNode 11 72 9 [1,2,0,8,0,4,0,5,6,7] [] [] t40439 = true := by
  dsimp only [t40439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72686_ok,t72687_ok,t72688_ok,t72689_ok]
  decide +kernel
def t40438 : CertTree := (.conflictDup 0 3 7 9)
theorem t40438_ok : checkTreeNode 11 72 9 [1,2,8,0,0,4,0,5,6,7] [] [] t40438 = true := by
  decide +kernel
def t40437 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t40437_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,0,5,6,7] [8] [] t40437 = true := by
  decide +kernel
def t40436 : CertTree := (.branch false t72682 [(2,t72683),(4,t72684),(6,t72685)])
theorem t40436_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,0,5,6,8] [] [] t40436 = true := by
  dsimp only [t40436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72682_ok,t72683_ok,t72684_ok,t72685_ok]
  decide +kernel
def t40435 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x54a524529029471e314824418820c2)] [])
theorem t40435_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,8,5,6,0] [] [] t40435 = true := by
  decide +kernel
def t40434 : CertTree := (.branch false t72678 [(2,t72679),(6,t72680),(9,t72681)])
theorem t40434_ok : checkTreeNode 11 72 9 [1,2,0,7,8,4,0,5,6,0] [] [] t40434 = true := by
  dsimp only [t40434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72678_ok,t72679_ok,t72680_ok,t72681_ok]
  decide +kernel
def t40433 : CertTree := (.conflictDup 0 3 7 9)
theorem t40433_ok : checkTreeNode 11 72 9 [1,2,8,7,0,4,0,5,6,0] [] [] t40433 = true := by
  decide +kernel
def t40432 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t40432_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,0,5,6,0] [8] [] t40432 = true := by
  decide +kernel
def t40431 : CertTree := (.branch false t72674 [(2,t72675),(3,t72676),(6,t72677)])
theorem t40431_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,0,5,8,7] [] [] t40431 = true := by
  dsimp only [t40431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72674_ok,t72675_ok,t72676_ok,t72677_ok]
  decide +kernel
def t40430 : CertTree := (.dual 9998 [(444,p 0x54a4a0524e292612929134618830c2),(667,p 0x15292812938d1c318818c2),(889,p 0xa92940b1c318818c2)] [])
theorem t40430_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,8,5,0,7] [] [] t40430 = true := by
  decide +kernel
def t40429 : CertTree := (.branch false t72670 [(2,t72671),(6,t72672),(8,t72673)])
theorem t40429_ok : checkTreeNode 11 72 9 [1,2,0,8,6,4,0,5,0,7] [] [] t40429 = true := by
  dsimp only [t40429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72670_ok,t72671_ok,t72672_ok,t72673_ok]
  decide +kernel
def t40428 : CertTree := (.conflictDup 1 3 4 6)
theorem t40428_ok : checkTreeNode 11 72 9 [1,2,8,0,6,4,0,5,0,7] [] [] t40428 = true := by
  decide +kernel
def t40427 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t40427_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,0,5,0,7] [8] [] t40427 = true := by
  decide +kernel
def t40426 : CertTree := (.branch false t72666 [(2,t72667),(3,t72668),(6,t72669)])
theorem t40426_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,0,5,7,8] [] [] t40426 = true := by
  dsimp only [t40426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72666_ok,t72667_ok,t72668_ok,t72669_ok]
  decide +kernel
def t40425 : CertTree := (.conflictDup 5 7 7 9)
theorem t40425_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,8,5,7,0] [] [] t40425 = true := by
  decide +kernel
def t40424 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t40424_ok : checkTreeNode 11 72 9 [1,2,0,8,6,4,0,5,7,0] [] [] t40424 = true := by
  decide +kernel
def t40423 : CertTree := (.conflictDup 1 3 4 6)
theorem t40423_ok : checkTreeNode 11 72 9 [1,2,8,0,6,4,0,5,7,0] [] [] t40423 = true := by
  decide +kernel
def t40422 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t40422_ok : checkTreeNode 11 72 9 [1,2,0,0,6,4,0,5,7,0] [8] [] t40422 = true := by
  decide +kernel
def t40421 : CertTree := (.branch false t72662 [(2,t72663),(4,t72664),(6,t72665)])
theorem t40421_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,0,5,8,7] [] [] t40421 = true := by
  dsimp only [t40421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72662_ok,t72663_ok,t72664_ok,t72665_ok]
  decide +kernel
def t40420 : CertTree := (.branch false t72658 [(2,t72659),(4,t72660),(8,t72661)])
theorem t40420_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,8,5,0,7] [] [] t40420 = true := by
  dsimp only [t40420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72658_ok,t72659_ok,t72660_ok,t72661_ok]
  decide +kernel
def t40419 : CertTree := (.branch false t72654 [(2,t72655),(6,t72656),(8,t72657)])
theorem t40419_ok : checkTreeNode 11 72 9 [1,2,0,6,8,4,0,5,0,7] [] [] t40419 = true := by
  dsimp only [t40419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72654_ok,t72655_ok,t72656_ok,t72657_ok]
  decide +kernel
def t40418 : CertTree := (.dual 4 [(1,p 0xa92941120e61a3148)] [])
theorem t40418_ok : checkTreeNode 11 72 9 [1,2,8,6,0,4,0,5,0,7] [] [] t40418 = true := by
  decide +kernel
def t40417 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t40417_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,0,5,0,7] [8] [] t40417 = true := by
  decide +kernel
def t40416 : CertTree := (.branch false t72650 [(2,t72651),(4,t72652),(6,t72653)])
theorem t40416_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,0,5,7,8] [] [] t40416 = true := by
  dsimp only [t40416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72650_ok,t72651_ok,t72652_ok,t72653_ok]
  decide +kernel
def t40415 : CertTree := (.conflictDup 5 7 7 9)
theorem t40415_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,8,5,7,0] [] [] t40415 = true := by
  decide +kernel
def t40414 : CertTree := (.conflictDup 4 6 7 9)
theorem t40414_ok : checkTreeNode 11 72 9 [1,2,0,6,8,4,0,5,7,0] [] [] t40414 = true := by
  decide +kernel
def t40413 : CertTree := (.dual 10001 [(455,p 0x15294914a41524e61a3148),(681,p 0x15294914a41320e61a3148),(1591,p 0x54a524529020e71a2948),(228,p 0x15294914a40739c314a),(227,p 0xa94a48a520294a)] [])
theorem t40413_ok : checkTreeNode 11 72 9 [1,2,8,6,0,4,0,5,7,0] [] [] t40413 = true := by
  decide +kernel
def t40412 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t40412_ok : checkTreeNode 11 72 9 [1,2,0,6,0,4,0,5,7,0] [8] [] t40412 = true := by
  decide +kernel
def t40411 : CertTree := (.advance 0 3 t72649)
theorem t40411_ok : checkTreeNode 11 72 9 [1,2,6,0,0,4,0,5,0,7] [] [] t40411 = true := by
  dsimp only [t40411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72649_ok]
  decide +kernel
def t19445 : CertTree := (.branch false t40462 [(2,t40463),(3,t40464),(4,t40465),(6,t40466)])
theorem t19445_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,0,5,7,6] [] [] t19445 = true := by
  dsimp only [t19445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40462_ok,t40463_ok,t40464_ok,t40465_ok,t40466_ok]
  decide +kernel
def t19444 : CertTree := (.branch false t40457 [(2,t40458),(3,t40459),(4,t40460),(8,t40461)])
theorem t19444_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,7,5,0,6] [] [] t19444 = true := by
  dsimp only [t19444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40457_ok,t40458_ok,t40459_ok,t40460_ok,t40461_ok]
  decide +kernel
def t19443 : CertTree := (.branch false t40452 [(2,t40453),(3,t40454),(6,t40455),(8,t40456)])
theorem t19443_ok : checkTreeNode 11 72 8 [1,2,0,0,7,4,0,5,0,6] [] [] t19443 = true := by
  dsimp only [t19443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40452_ok,t40453_ok,t40454_ok,t40455_ok,t40456_ok]
  decide +kernel
def t19442 : CertTree := (.branch false t40447 [(2,t40448),(4,t40449),(6,t40450),(8,t40451)])
theorem t19442_ok : checkTreeNode 11 72 8 [1,2,0,7,0,4,0,5,0,6] [] [] t19442 = true := by
  dsimp only [t19442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40447_ok,t40448_ok,t40449_ok,t40450_ok,t40451_ok]
  decide +kernel
def t19441 : CertTree := (.branch false t40442 [(3,t40443),(4,t40444),(6,t40445),(8,t40446)])
theorem t19441_ok : checkTreeNode 11 72 8 [1,2,7,0,0,4,0,5,0,6] [] [] t19441 = true := by
  dsimp only [t19441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40442_ok,t40443_ok,t40444_ok,t40445_ok,t40446_ok]
  decide +kernel
def t19440 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t19440_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,0,5,0,6] [7] [] t19440 = true := by
  decide +kernel
def t19439 : CertTree := (.branch false t40437 [(2,t40438),(3,t40439),(4,t40440),(6,t40441)])
theorem t19439_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,0,5,6,7] [] [] t19439 = true := by
  dsimp only [t19439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40437_ok,t40438_ok,t40439_ok,t40440_ok,t40441_ok]
  decide +kernel
def t19438 : CertTree := (.conflictDup 5 7 7 9)
theorem t19438_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,7,5,6,0] [] [] t19438 = true := by
  decide +kernel
def t19437 : CertTree := (.conflictDup 4 6 7 9)
theorem t19437_ok : checkTreeNode 11 72 8 [1,2,0,0,7,4,0,5,6,0] [] [] t19437 = true := by
  decide +kernel
def t19436 : CertTree := (.branch false t40432 [(2,t40433),(4,t40434),(6,t40435),(9,t40436)])
theorem t19436_ok : checkTreeNode 11 72 8 [1,2,0,7,0,4,0,5,6,0] [] [] t19436 = true := by
  dsimp only [t19436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40432_ok,t40433_ok,t40434_ok,t40435_ok,t40436_ok]
  decide +kernel
def t19435 : CertTree := (.dual 10000 [(1111,p 0x15294914a4111ce61a58841842082102),(2222,p 0xa94a4911ce61a2108),(2223,p 0x294a162108)] [])
theorem t19435_ok : checkTreeNode 11 72 8 [1,2,7,0,0,4,0,5,6,0] [] [] t19435 = true := by
  decide +kernel
def t19434 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t19434_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,0,5,6,0] [7] [] t19434 = true := by
  decide +kernel
def t19433 : CertTree := (.branch false t40427 [(2,t40428),(3,t40429),(6,t40430),(8,t40431)])
theorem t19433_ok : checkTreeNode 11 72 8 [1,2,0,0,6,4,0,5,0,7] [] [] t19433 = true := by
  dsimp only [t19433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40427_ok,t40428_ok,t40429_ok,t40430_ok,t40431_ok]
  decide +kernel
def t19432 : CertTree := (.branch false t40422 [(2,t40423),(3,t40424),(6,t40425),(9,t40426)])
theorem t19432_ok : checkTreeNode 11 72 8 [1,2,0,0,6,4,0,5,7,0] [] [] t19432 = true := by
  dsimp only [t19432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40422_ok,t40423_ok,t40424_ok,t40425_ok,t40426_ok]
  decide +kernel
def t19431 : CertTree := (.dual 10005 [(556,p 0x1554a4a0524e292614928f34618830c2),(555,p 0x2aa94940d1c318818c2),(556,p 0x2aa94940b1c318818c2),(3333,p 0x5294)] [])
theorem t19431_ok : checkTreeNode 11 72 8 [1,2,0,0,6,4,7,5,0,0] [] [] t19431 = true := by
  decide +kernel
def t19430 : CertTree := (.dual 9999 [(278,p 0x1554a4a0a94730939449c834618830c2),(555,p 0x1554a4a0a92730839441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t19430_ok : checkTreeNode 11 72 8 [1,2,0,7,6,4,0,5,0,0] [] [] t19430 = true := by
  decide +kernel
def t19429 : CertTree := (.conflictDup 0 3 4 6)
theorem t19429_ok : checkTreeNode 11 72 8 [1,2,7,0,6,4,0,5,0,0] [] [] t19429 = true := by
  decide +kernel
def t19428 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t19428_ok : checkTreeNode 11 72 8 [1,2,0,0,6,4,0,5,0,0] [7] [] t19428 = true := by
  decide +kernel
def t19427 : CertTree := (.branch false t40417 [(2,t40418),(4,t40419),(6,t40420),(8,t40421)])
theorem t19427_ok : checkTreeNode 11 72 8 [1,2,0,6,0,4,0,5,0,7] [] [] t19427 = true := by
  dsimp only [t19427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40417_ok,t40418_ok,t40419_ok,t40420_ok,t40421_ok]
  decide +kernel
def t19426 : CertTree := (.branch false t40412 [(2,t40413),(4,t40414),(6,t40415),(9,t40416)])
theorem t19426_ok : checkTreeNode 11 72 8 [1,2,0,6,0,4,0,5,7,0] [] [] t19426 = true := by
  dsimp only [t19426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40412_ok,t40413_ok,t40414_ok,t40415_ok,t40416_ok]
  decide +kernel
def t19425 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t19425_ok : checkTreeNode 11 72 8 [1,2,0,6,0,4,7,5,0,0] [] [] t19425 = true := by
  decide +kernel
def t19424 : CertTree := (.dual 9999 [(278,p 0x1554a4a0a94730939449c834618830c2),(555,p 0x1554a4a0a92730839441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t19424_ok : checkTreeNode 11 72 8 [1,2,0,6,7,4,0,5,0,0] [] [] t19424 = true := by
  decide +kernel
def t19423 : CertTree := (.dual 8 [(1,p 0x55529282239cc3452902946),(1,p 0x2a5252447398314a),(2,p 0xa92948739c294a),(1,p 0x5294)] [])
theorem t19423_ok : checkTreeNode 11 72 8 [1,2,7,6,0,4,0,5,0,0] [] [] t19423 = true := by
  decide +kernel
def t19422 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t19422_ok : checkTreeNode 11 72 8 [1,2,0,6,0,4,0,5,0,0] [7] [] t19422 = true := by
  decide +kernel
def t19421 : CertTree := (.advance 1 3 t40411)
theorem t19421_ok : checkTreeNode 11 72 8 [1,2,6,0,0,4,0,5,0,7] [] [] t19421 = true := by
  dsimp only [t19421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40411_ok]
  decide +kernel
def t19420 : CertTree := (.dual 10002 [(1429,p 0x15294914a41120e61a58841842082102),(2857,p 0x52941ce71a2108),(2857,p 0x5294)] [])
theorem t19420_ok : checkTreeNode 11 72 8 [1,2,6,0,0,4,0,5,7,0] [] [] t19420 = true := by
  decide +kernel
def t19419 : CertTree := (.dual 16 [(1,p 0x1554a4a04a4e25261e68c41862082102),(1,p 0x2aa94940f24420c2104),(1,p 0x2aa94940d24420c2104),(1,p 0x54a4a4314a),(5,p 0x5294)] [])
theorem t19419_ok : checkTreeNode 11 72 8 [1,2,6,0,0,4,7,5,0,0] [] [] t19419 = true := by
  decide +kernel
def t19418 : CertTree := (.dual 10005 [(556,p 0x1554a4a0a92730939478c41862083102),(2777,p 0x2a992940739c2108),(5000,p 0x5294)] [])
theorem t19418_ok : checkTreeNode 11 72 8 [1,2,6,0,7,4,0,5,0,0] [] [] t19418 = true := by
  decide +kernel
def t19417 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t19417_ok : checkTreeNode 11 72 8 [1,2,6,7,0,4,0,5,0,0] [] [] t19417 = true := by
  decide +kernel
def t19416 : CertTree := (.dual 30 [(1,p 0x2aa94941528e62278c41852082902),(2,p 0x2aa94941520e61e68a41842082102),(2,p 0x2aa94940f1ce61a2908),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t19416_ok : checkTreeNode 11 72 8 [1,2,6,0,0,4,0,5,0,0] [7] [] t19416 = true := by
  decide +kernel
def t7030 : CertTree := (.branch false t19440 [(2,t19441),(3,t19442),(4,t19443),(6,t19444),(8,t19445)])
theorem t7030_ok : checkTreeNode 11 72 7 [1,2,0,0,0,4,0,5,0,6] [] [] t7030 = true := by
  dsimp only [t7030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19440_ok,t19441_ok,t19442_ok,t19443_ok,t19444_ok,t19445_ok]
  decide +kernel
def t7029 : CertTree := (.branch false t19434 [(2,t19435),(3,t19436),(4,t19437),(6,t19438),(9,t19439)])
theorem t7029_ok : checkTreeNode 11 72 7 [1,2,0,0,0,4,0,5,6,0] [] [] t7029 = true := by
  dsimp only [t7029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19434_ok,t19435_ok,t19436_ok,t19437_ok,t19438_ok,t19439_ok]
  decide +kernel
def t7028 : CertTree := (.dual 6 [(1,p 0x2aa94940949c4a4c44d24418820c2)] [])
theorem t7028_ok : checkTreeNode 11 72 7 [1,2,0,0,0,4,6,5,0,0] [] [] t7028 = true := by
  decide +kernel
def t7027 : CertTree := (.branch false t19428 [(2,t19429),(3,t19430),(6,t19431),(8,t19432),(9,t19433)])
theorem t7027_ok : checkTreeNode 11 72 7 [1,2,0,0,6,4,0,5,0,0] [] [] t7027 = true := by
  dsimp only [t7027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19428_ok,t19429_ok,t19430_ok,t19431_ok,t19432_ok,t19433_ok]
  decide +kernel
def t7026 : CertTree := (.branch false t19422 [(2,t19423),(4,t19424),(6,t19425),(8,t19426),(9,t19427)])
theorem t7026_ok : checkTreeNode 11 72 7 [1,2,0,6,0,4,0,5,0,0] [] [] t7026 = true := by
  dsimp only [t7026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19422_ok,t19423_ok,t19424_ok,t19425_ok,t19426_ok,t19427_ok]
  decide +kernel
def t7025 : CertTree := (.branch false t19416 [(3,t19417),(4,t19418),(6,t19419),(8,t19420),(9,t19421)])
theorem t7025_ok : checkTreeNode 11 72 7 [1,2,6,0,0,4,0,5,0,0] [] [] t7025 = true := by
  dsimp only [t7025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19416_ok,t19417_ok,t19418_ok,t19419_ok,t19420_ok,t19421_ok]
  decide +kernel
def t7024 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f34518828c2),(2,p 0x55529282a41cc3cd2c418820c2),(2,p 0x55529281e39cc34b1c318818c2),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t7024_ok : checkTreeNode 11 72 7 [1,2,0,0,0,4,0,5,0,0] [6] [] t7024 = true := by
  decide +kernel
def t1996 : CertTree := (.branch false t7024 [(2,t7025),(3,t7026),(4,t7027),(6,t7028),(8,t7029),(9,t7030)])
theorem t1996_ok : checkTreeNode 11 72 6 [1,2,0,0,0,4,0,5,0,0] [] [] t1996 = true := by
  dsimp only [t1996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7024_ok,t7025_ok,t7026_ok,t7027_ok,t7028_ok,t7029_ok,t7030_ok]
  decide +kernel
end Pure11L72
