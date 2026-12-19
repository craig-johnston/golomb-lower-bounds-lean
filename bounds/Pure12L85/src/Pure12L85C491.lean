import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t187848 : CertTree := (.conflictDup 4 7 8 11)
theorem t187848_ok : checkTreeNode 12 85 14 [1,3,11,0,2,6,13,10,9,7,5] [] [] t187848 = true := by
  decide +kernel
def t187847 : CertTree := (.conflictDup 3 6 8 11)
theorem t187847_ok : checkTreeNode 12 85 14 [1,3,11,13,2,6,0,10,9,7,5] [] [] t187847 = true := by
  decide +kernel
def t187846 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t187846_ok : checkTreeNode 12 85 14 [1,3,11,0,2,6,0,10,9,7,5] [13] [] t187846 = true := by
  decide +kernel
def t187845 : CertTree := (.conflictDup 6 8 8 11)
theorem t187845_ok : checkTreeNode 12 85 14 [1,3,11,0,2,6,13,9,10,7,5] [] [] t187845 = true := by
  decide +kernel
def t187844 : CertTree := (.conflictDup 2 5 7 10)
theorem t187844_ok : checkTreeNode 12 85 14 [1,3,11,13,2,6,0,9,10,7,5] [] [] t187844 = true := by
  decide +kernel
def t187843 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t187843_ok : checkTreeNode 12 85 14 [1,3,11,0,2,6,0,9,10,7,5] [13] [] t187843 = true := by
  decide +kernel
def t160496 : CertTree := (.conflictDup 6 8 8 10)
theorem t160496_ok : checkTreeNode 12 85 13 [1,3,11,0,2,7,12,6,10,8,5] [] [] t160496 = true := by
  decide +kernel
def t160495 : CertTree := (.conflictDup 2 4 8 11)
theorem t160495_ok : checkTreeNode 12 85 13 [1,3,11,12,2,7,0,6,10,8,5] [] [] t160495 = true := by
  decide +kernel
def t160494 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t160494_ok : checkTreeNode 12 85 13 [1,3,11,0,2,7,0,6,10,8,5] [12] [] t160494 = true := by
  decide +kernel
def t160493 : CertTree := (.dual 9 [(1,p 0x44831468a41852082902),(2,p 0x318c)] [])
theorem t160493_ok : checkTreeNode 12 85 13 [1,3,7,0,2,0,6,12,9,8,5] [] [] t160493 = true := by
  decide +kernel
def t160492 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t160492_ok : checkTreeNode 12 85 13 [1,3,7,0,2,12,6,0,9,8,5] [] [] t160492 = true := by
  decide +kernel
def t160491 : CertTree := (.conflictDup 1 4 8 11)
theorem t160491_ok : checkTreeNode 12 85 13 [1,3,7,12,2,0,6,0,9,8,5] [] [] t160491 = true := by
  decide +kernel
def t160490 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t160490_ok : checkTreeNode 12 85 13 [1,3,7,0,2,0,6,0,9,8,5] [12] [] t160490 = true := by
  decide +kernel
def t160489 : CertTree := (.dual 11 [(1,p 0x44831468a41852082902),(1,p 0x3c73142908)] [])
theorem t160489_ok : checkTreeNode 12 85 13 [1,3,7,0,2,0,6,12,8,9,5] [] [] t160489 = true := by
  decide +kernel
def t160488 : CertTree := (.conflictDup 4 6 9 11)
theorem t160488_ok : checkTreeNode 12 85 13 [1,3,7,0,2,12,6,0,8,9,5] [] [] t160488 = true := by
  decide +kernel
def t160487 : CertTree := (.conflictDup 3 5 9 11)
theorem t160487_ok : checkTreeNode 12 85 13 [1,3,7,12,2,0,6,0,8,9,5] [] [] t160487 = true := by
  decide +kernel
def t160486 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t160486_ok : checkTreeNode 12 85 13 [1,3,7,0,2,0,6,0,8,9,5] [12] [] t160486 = true := by
  decide +kernel
def t160485 : CertTree := (.branch false t187846 [(3,t187847),(6,t187848)])
theorem t160485_ok : checkTreeNode 12 85 13 [1,3,11,0,2,6,0,10,9,7,5] [] [] t160485 = true := by
  dsimp only [t160485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187846_ok,t187847_ok,t187848_ok]
  decide +kernel
def t160484 : CertTree := (.branch false t187843 [(3,t187844),(6,t187845)])
theorem t160484_ok : checkTreeNode 12 85 13 [1,3,11,0,2,6,0,9,10,7,5] [] [] t160484 = true := by
  dsimp only [t160484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187843_ok,t187844_ok,t187845_ok]
  decide +kernel
def t122176 : CertTree := (.conflictDup 4 7 8 11)
theorem t122176_ok : checkTreeNode 12 85 12 [1,3,0,0,2,8,11,6,9,7,5] [] [] t122176 = true := by
  decide +kernel
def t122175 : CertTree := (.conflictDup 3 6 8 11)
theorem t122175_ok : checkTreeNode 12 85 12 [1,3,0,11,2,8,0,6,9,7,5] [] [] t122175 = true := by
  decide +kernel
def t122174 : CertTree := (.conflictDup 0 3 7 9)
theorem t122174_ok : checkTreeNode 12 85 12 [1,3,11,0,2,8,0,6,9,7,5] [] [] t122174 = true := by
  decide +kernel
def t122173 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122173_ok : checkTreeNode 12 85 12 [1,3,0,0,2,8,0,6,9,7,5] [11] [] t122173 = true := by
  decide +kernel
def t122172 : CertTree := (.conflictDup 4 7 8 11)
theorem t122172_ok : checkTreeNode 12 85 12 [1,3,0,0,2,8,11,6,7,9,5] [] [] t122172 = true := by
  decide +kernel
def t122171 : CertTree := (.conflictDup 3 6 8 11)
theorem t122171_ok : checkTreeNode 12 85 12 [1,3,0,11,2,8,0,6,7,9,5] [] [] t122171 = true := by
  decide +kernel
def t122170 : CertTree := (.conflictDup 1 3 9 11)
theorem t122170_ok : checkTreeNode 12 85 12 [1,3,11,0,2,8,0,6,7,9,5] [] [] t122170 = true := by
  decide +kernel
def t122169 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122169_ok : checkTreeNode 12 85 12 [1,3,0,0,2,8,0,6,7,9,5] [11] [] t122169 = true := by
  decide +kernel
def t122168 : CertTree := (.conflictDup 5 7 8 10)
theorem t122168_ok : checkTreeNode 12 85 12 [1,3,0,0,2,7,11,6,10,8,5] [] [] t122168 = true := by
  decide +kernel
def t122167 : CertTree := (.conflictDup 3 5 9 11)
theorem t122167_ok : checkTreeNode 12 85 12 [1,3,0,11,2,7,0,6,10,8,5] [] [] t122167 = true := by
  decide +kernel
def t122166 : CertTree := (.branch false t160494 [(3,t160495),(6,t160496)])
theorem t122166_ok : checkTreeNode 12 85 12 [1,3,11,0,2,7,0,6,10,8,5] [] [] t122166 = true := by
  dsimp only [t122166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160494_ok,t160495_ok,t160496_ok]
  decide +kernel
def t122165 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122165_ok : checkTreeNode 12 85 12 [1,3,0,0,2,7,0,6,10,8,5] [11] [] t122165 = true := by
  decide +kernel
def t122164 : CertTree := (.branch false t160490 [(3,t160491),(5,t160492),(7,t160493)])
theorem t122164_ok : checkTreeNode 12 85 12 [1,3,7,0,2,0,6,0,9,8,5] [] [] t122164 = true := by
  dsimp only [t122164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160490_ok,t160491_ok,t160492_ok,t160493_ok]
  decide +kernel
def t122163 : CertTree := (.branch false t160486 [(3,t160487),(5,t160488),(7,t160489)])
theorem t122163_ok : checkTreeNode 12 85 12 [1,3,7,0,2,0,6,0,8,9,5] [] [] t122163 = true := by
  dsimp only [t122163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160486_ok,t160487_ok,t160488_ok,t160489_ok]
  decide +kernel
def t122162 : CertTree := (.conflictDup 6 8 8 11)
theorem t122162_ok : checkTreeNode 12 85 12 [1,3,0,0,2,6,11,10,9,7,5] [] [] t122162 = true := by
  decide +kernel
def t122161 : CertTree := (.conflictDup 3 6 7 9)
theorem t122161_ok : checkTreeNode 12 85 12 [1,3,0,11,2,6,0,10,9,7,5] [] [] t122161 = true := by
  decide +kernel
def t122160 : CertTree := (.advance 9 11 t160485)
theorem t122160_ok : checkTreeNode 12 85 12 [1,3,11,0,2,6,0,10,9,7,5] [] [] t122160 = true := by
  dsimp only [t122160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160485_ok]
  decide +kernel
def t122159 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122159_ok : checkTreeNode 12 85 12 [1,3,0,0,2,6,0,10,9,7,5] [11] [] t122159 = true := by
  decide +kernel
def t122158 : CertTree := (.conflictDup 5 7 8 10)
theorem t122158_ok : checkTreeNode 12 85 12 [1,3,0,0,2,6,11,9,10,7,5] [] [] t122158 = true := by
  decide +kernel
def t122157 : CertTree := (.conflictDup 3 6 7 9)
theorem t122157_ok : checkTreeNode 12 85 12 [1,3,0,11,2,6,0,9,10,7,5] [] [] t122157 = true := by
  decide +kernel
def t122156 : CertTree := (.advance 9 11 t160484)
theorem t122156_ok : checkTreeNode 12 85 12 [1,3,11,0,2,6,0,9,10,7,5] [] [] t122156 = true := by
  dsimp only [t122156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160484_ok]
  decide +kernel
def t122155 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122155_ok : checkTreeNode 12 85 12 [1,3,0,0,2,6,0,9,10,7,5] [11] [] t122155 = true := by
  decide +kernel
def t85166 : CertTree := (.conflictDup 4 7 7 10)
theorem t85166_ok : checkTreeNode 12 85 11 [1,3,0,0,2,9,10,6,8,7,5] [] [] t85166 = true := by
  decide +kernel
def t85165 : CertTree := (.conflictDup 3 5 9 11)
theorem t85165_ok : checkTreeNode 12 85 11 [1,3,0,10,2,9,0,6,8,7,5] [] [] t85165 = true := by
  decide +kernel
def t85164 : CertTree := (.conflictDup 0 3 7 9)
theorem t85164_ok : checkTreeNode 12 85 11 [1,3,10,0,2,9,0,6,8,7,5] [] [] t85164 = true := by
  decide +kernel
def t85163 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t85163_ok : checkTreeNode 12 85 11 [1,3,0,0,2,9,0,6,8,7,5] [10] [] t85163 = true := by
  decide +kernel
def t85162 : CertTree := (.branch false t122173 [(2,t122174),(3,t122175),(6,t122176)])
theorem t85162_ok : checkTreeNode 12 85 11 [1,3,0,0,2,8,0,6,9,7,5] [] [] t85162 = true := by
  dsimp only [t85162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122173_ok,t122174_ok,t122175_ok,t122176_ok]
  decide +kernel
def t85161 : CertTree := (.branch false t122169 [(2,t122170),(3,t122171),(6,t122172)])
theorem t85161_ok : checkTreeNode 12 85 11 [1,3,0,0,2,8,0,6,7,9,5] [] [] t85161 = true := by
  dsimp only [t85161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122169_ok,t122170_ok,t122171_ok,t122172_ok]
  decide +kernel
def t85160 : CertTree := (.branch false t122165 [(2,t122166),(3,t122167),(6,t122168)])
theorem t85160_ok : checkTreeNode 12 85 11 [1,3,0,0,2,7,0,6,10,8,5] [] [] t85160 = true := by
  dsimp only [t85160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122165_ok,t122166_ok,t122167_ok,t122168_ok]
  decide +kernel
def t85159 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292614929134618830c2),(277,p 0xb92940b1c318818c2),(834,p 0x14948b1c318818c2)] [])
theorem t85159_ok : checkTreeNode 12 85 11 [1,3,0,0,2,7,10,6,0,8,5] [] [] t85159 = true := by
  decide +kernel
def t85158 : CertTree := (.dual 9997 [(833,p 0x5cb4a0992730939441c834618830c2),(2500,p 0x4a52)] [])
theorem t85158_ok : checkTreeNode 12 85 11 [1,3,0,10,2,7,0,6,0,8,5] [] [] t85158 = true := by
  decide +kernel
def t85157 : CertTree := (.conflictDup 1 3 9 11)
theorem t85157_ok : checkTreeNode 12 85 11 [1,3,10,0,2,7,0,6,0,8,5] [] [] t85157 = true := by
  decide +kernel
def t85156 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t85156_ok : checkTreeNode 12 85 11 [1,3,0,0,2,7,0,6,0,8,5] [10] [] t85156 = true := by
  decide +kernel
def t85155 : CertTree := (.conflictDup 6 8 8 10)
theorem t85155_ok : checkTreeNode 12 85 11 [1,3,8,0,2,0,6,10,7,9,5] [] [] t85155 = true := by
  decide +kernel
def t85154 : CertTree := (.conflictDup 5 7 8 10)
theorem t85154_ok : checkTreeNode 12 85 11 [1,3,8,0,2,10,6,0,7,9,5] [] [] t85154 = true := by
  decide +kernel
def t85153 : CertTree := (.conflictDup 1 4 8 11)
theorem t85153_ok : checkTreeNode 12 85 11 [1,3,8,10,2,0,6,0,7,9,5] [] [] t85153 = true := by
  decide +kernel
def t85152 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85152_ok : checkTreeNode 12 85 11 [1,3,8,0,2,0,6,0,7,9,5] [10] [] t85152 = true := by
  decide +kernel
def t85151 : CertTree := (.advance 0 3 t122164)
theorem t85151_ok : checkTreeNode 12 85 11 [1,3,7,0,2,0,6,0,9,8,5] [] [] t85151 = true := by
  dsimp only [t85151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122164_ok]
  decide +kernel
def t85150 : CertTree := (.advance 0 3 t122163)
theorem t85150_ok : checkTreeNode 12 85 11 [1,3,7,0,2,0,6,0,8,9,5] [] [] t85150 = true := by
  dsimp only [t85150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122163_ok]
  decide +kernel
def t85149 : CertTree := (.branch false t122159 [(2,t122160),(3,t122161),(6,t122162)])
theorem t85149_ok : checkTreeNode 12 85 11 [1,3,0,0,2,6,0,10,9,7,5] [] [] t85149 = true := by
  dsimp only [t85149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122159_ok,t122160_ok,t122161_ok,t122162_ok]
  decide +kernel
def t85148 : CertTree := (.conflictDup 5 7 8 10)
theorem t85148_ok : checkTreeNode 12 85 11 [1,3,0,0,2,6,10,0,9,7,5] [] [] t85148 = true := by
  decide +kernel
def t85147 : CertTree := (.conflictDup 3 5 9 11)
theorem t85147_ok : checkTreeNode 12 85 11 [1,3,0,10,2,6,0,0,9,7,5] [] [] t85147 = true := by
  decide +kernel
def t85146 : CertTree := (.dual 2 [(1,p 0x44739c2908),(1,p 0x2239ce)] [])
theorem t85146_ok : checkTreeNode 12 85 11 [1,3,10,0,2,6,0,0,9,7,5] [] [] t85146 = true := by
  decide +kernel
def t85145 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t85145_ok : checkTreeNode 12 85 11 [1,3,0,0,2,6,0,0,9,7,5] [10] [] t85145 = true := by
  decide +kernel
def t85144 : CertTree := (.branch false t122155 [(2,t122156),(3,t122157),(6,t122158)])
theorem t85144_ok : checkTreeNode 12 85 11 [1,3,0,0,2,6,0,9,10,7,5] [] [] t85144 = true := by
  dsimp only [t85144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122155_ok,t122156_ok,t122157_ok,t122158_ok]
  decide +kernel
def t85143 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292614929134618830c2),(277,p 0xb92940b1c318818c2),(834,p 0x14948b1c318818c2)] [])
theorem t85143_ok : checkTreeNode 12 85 11 [1,3,0,0,2,6,10,9,0,7,5] [] [] t85143 = true := by
  decide +kernel
def t85142 : CertTree := (.conflictDup 3 5 9 11)
theorem t85142_ok : checkTreeNode 12 85 11 [1,3,0,10,2,6,0,9,0,7,5] [] [] t85142 = true := by
  decide +kernel
def t85141 : CertTree := (.dual 2 [(1,p 0x12948739c2908),(1,p 0x94a439ce)] [])
theorem t85141_ok : checkTreeNode 12 85 11 [1,3,10,0,2,6,0,9,0,7,5] [] [] t85141 = true := by
  decide +kernel
def t85140 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t85140_ok : checkTreeNode 12 85 11 [1,3,0,0,2,6,0,9,0,7,5] [10] [] t85140 = true := by
  decide +kernel
def t49226 : CertTree := (.conflictDup 6 8 8 10)
theorem t49226_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,9,6,8,7,5] [] [] t49226 = true := by
  decide +kernel
def t49225 : CertTree := (.branch false t85163 [(2,t85164),(3,t85165),(6,t85166)])
theorem t49225_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,0,6,8,7,5] [] [] t49225 = true := by
  dsimp only [t49225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85163_ok,t85164_ok,t85165_ok,t85166_ok]
  decide +kernel
def t49224 : CertTree := (.dual 10000 [(741,p 0x1544831439882c518828c2),(370,p 0x1344831431882c518828c2),(741,p 0x79a318a)] [])
theorem t49224_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,0,6,8,7,5] [] [] t49224 = true := by
  decide +kernel
def t49223 : CertTree := (.conflictDup 1 3 9 11)
theorem t49223_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,0,6,8,7,5] [] [] t49223 = true := by
  decide +kernel
def t49222 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t49222_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,0,6,8,7,5] [9] [] t49222 = true := by
  decide +kernel
def t49221 : CertTree := (.dual 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t49221_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,8,6,9,7,5] [] [] t49221 = true := by
  decide +kernel
def t49220 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292614929134618830c2),(833,p 0xa92940b1c318818c2),(278,p 0x12948b1c318818c2)] [])
theorem t49220_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,8,6,0,7,5] [] [] t49220 = true := by
  decide +kernel
def t49219 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t49219_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,8,6,0,7,5] [] [] t49219 = true := by
  decide +kernel
def t49218 : CertTree := (.conflictDup 1 3 9 11)
theorem t49218_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,8,6,0,7,5] [] [] t49218 = true := by
  decide +kernel
def t49217 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t49217_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,8,6,0,7,5] [9] [] t49217 = true := by
  decide +kernel
def t49216 : CertTree := (.advance 4 6 t85162)
theorem t49216_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,0,6,9,7,5] [] [] t49216 = true := by
  dsimp only [t49216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85162_ok]
  decide +kernel
def t49215 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e292614929134618830c2),(1,p 0xa92940b1c318818c2),(1,p 0x18c6)] [])
theorem t49215_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,9,6,0,7,5] [] [] t49215 = true := by
  decide +kernel
def t49214 : CertTree := (.dual 9997 [(833,p 0x5cb4a0a92730839441c834618830c2),(834,p 0x94a439ce)] [])
theorem t49214_ok : checkTreeNode 12 85 10 [1,3,0,9,2,8,0,6,0,7,5] [] [] t49214 = true := by
  decide +kernel
def t49213 : CertTree := (.conflictDup 1 3 9 11)
theorem t49213_ok : checkTreeNode 12 85 10 [1,3,9,0,2,8,0,6,0,7,5] [] [] t49213 = true := by
  decide +kernel
def t49212 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t49212_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,0,6,0,7,5] [9] [] t49212 = true := by
  decide +kernel
def t49211 : CertTree := (.advance 4 6 t85161)
theorem t49211_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,0,6,7,9,5] [] [] t49211 = true := by
  dsimp only [t49211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85161_ok]
  decide +kernel
def t49210 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t49210_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,9,6,7,0,5] [] [] t49210 = true := by
  decide +kernel
def t49209 : CertTree := (.dual 10000 [(370,p 0xb96a48b520b94730939449c834618830c2),(556,p 0xb96a48b520992730739439c834518828c2),(3333,p 0x5294)] [])
theorem t49209_ok : checkTreeNode 12 85 10 [1,3,0,9,2,8,0,6,7,0,5] [] [] t49209 = true := by
  decide +kernel
def t49208 : CertTree := (.conflictDup 0 3 7 9)
theorem t49208_ok : checkTreeNode 12 85 10 [1,3,9,0,2,8,0,6,7,0,5] [] [] t49208 = true := by
  decide +kernel
def t49207 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t49207_ok : checkTreeNode 12 85 10 [1,3,0,0,2,8,0,6,7,0,5] [9] [] t49207 = true := by
  decide +kernel
def t49206 : CertTree := (.branch false t85156 [(2,t85157),(3,t85158),(6,t85159),(8,t85160)])
theorem t49206_ok : checkTreeNode 12 85 10 [1,3,0,0,2,7,0,6,0,8,5] [] [] t49206 = true := by
  dsimp only [t49206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85156_ok,t85157_ok,t85158_ok,t85159_ok,t85160_ok]
  decide +kernel
def t49205 : CertTree := (.conflictDup 6 8 8 10)
theorem t49205_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,6,9,8,7,5] [] [] t49205 = true := by
  decide +kernel
def t49204 : CertTree := (.conflictDup 5 7 8 10)
theorem t49204_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,6,0,8,7,5] [] [] t49204 = true := by
  decide +kernel
def t49203 : CertTree := (.dual 10000 [(1111,p 0x2e520e44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t49203_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,6,0,8,7,5] [] [] t49203 = true := by
  decide +kernel
def t49202 : CertTree := (.conflictDup 1 3 9 11)
theorem t49202_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,6,0,8,7,5] [] [] t49202 = true := by
  decide +kernel
def t49201 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49201_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,6,0,8,7,5] [9] [] t49201 = true := by
  decide +kernel
def t49200 : CertTree := (.dual 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t49200_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,6,8,9,7,5] [] [] t49200 = true := by
  decide +kernel
def t49199 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e292614929134618830c2),(1,p 0xa92940b1c318818c2),(1,p 0x18c6)] [])
theorem t49199_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,6,8,0,7,5] [] [] t49199 = true := by
  decide +kernel
def t49198 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t49198_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,6,8,0,7,5] [] [] t49198 = true := by
  decide +kernel
def t49197 : CertTree := (.conflictDup 1 3 9 11)
theorem t49197_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,6,8,0,7,5] [] [] t49197 = true := by
  decide +kernel
def t49196 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t49196_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,6,8,0,7,5] [9] [] t49196 = true := by
  decide +kernel
def t49195 : CertTree := (.conflictDup 6 8 8 10)
theorem t49195_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,6,9,7,8,5] [] [] t49195 = true := by
  decide +kernel
def t49194 : CertTree := (.conflictDup 5 7 8 10)
theorem t49194_ok : checkTreeNode 12 85 10 [1,3,0,0,2,9,6,0,7,8,5] [] [] t49194 = true := by
  decide +kernel
def t49193 : CertTree := (.dual 10001 [(118,p 0x2e5a0e54931441883c718838c2),(470,p 0x2e5a0e4c8314398834518828c2),(353,p 0x2e520e448314398834518828c2)] [])
theorem t49193_ok : checkTreeNode 12 85 10 [1,3,0,9,2,0,6,0,7,8,5] [] [] t49193 = true := by
  decide +kernel
def t49192 : CertTree := (.conflictDup 0 3 9 11)
theorem t49192_ok : checkTreeNode 12 85 10 [1,3,9,0,2,0,6,0,7,8,5] [] [] t49192 = true := by
  decide +kernel
def t49191 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49191_ok : checkTreeNode 12 85 10 [1,3,0,0,2,0,6,0,7,8,5] [9] [] t49191 = true := by
  decide +kernel
def t49190 : CertTree := (.branch false t85152 [(3,t85153),(5,t85154),(7,t85155)])
theorem t49190_ok : checkTreeNode 12 85 10 [1,3,8,0,2,0,6,0,7,9,5] [] [] t49190 = true := by
  dsimp only [t49190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85152_ok,t85153_ok,t85154_ok,t85155_ok]
  decide +kernel
def t49189 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t49189_ok : checkTreeNode 12 85 10 [1,3,8,0,2,0,6,9,7,0,5] [] [] t49189 = true := by
  decide +kernel
def t49188 : CertTree := (.conflictDup 1 3 4 6)
theorem t49188_ok : checkTreeNode 12 85 10 [1,3,8,0,2,9,6,0,7,0,5] [] [] t49188 = true := by
  decide +kernel
def t49187 : CertTree := (.conflictDup 1 3 3 5)
theorem t49187_ok : checkTreeNode 12 85 10 [1,3,8,9,2,0,6,0,7,0,5] [] [] t49187 = true := by
  decide +kernel
def t49186 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49186_ok : checkTreeNode 12 85 10 [1,3,8,0,2,0,6,0,7,0,5] [9] [] t49186 = true := by
  decide +kernel
def t49185 : CertTree := (.advance 1 3 t85151)
theorem t49185_ok : checkTreeNode 12 85 10 [1,3,7,0,2,0,6,0,9,8,5] [] [] t49185 = true := by
  dsimp only [t49185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85151_ok]
  decide +kernel
def t49184 : CertTree := (.dual 9 [(1,p 0x5cb4a0524e44831468a41852082902),(1,p 0x25291a318a)] [])
theorem t49184_ok : checkTreeNode 12 85 10 [1,3,7,0,2,0,6,9,0,8,5] [] [] t49184 = true := by
  decide +kernel
def t49183 : CertTree := (.conflictDup 0 3 4 6)
theorem t49183_ok : checkTreeNode 12 85 10 [1,3,7,0,2,9,6,0,0,8,5] [] [] t49183 = true := by
  decide +kernel
def t49182 : CertTree := (.conflictDup 0 3 3 5)
theorem t49182_ok : checkTreeNode 12 85 10 [1,3,7,9,2,0,6,0,0,8,5] [] [] t49182 = true := by
  decide +kernel
def t49181 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t49181_ok : checkTreeNode 12 85 10 [1,3,7,0,2,0,6,0,0,8,5] [9] [] t49181 = true := by
  decide +kernel
def t49180 : CertTree := (.advance 1 3 t85150)
theorem t49180_ok : checkTreeNode 12 85 10 [1,3,7,0,2,0,6,0,8,9,5] [] [] t49180 = true := by
  dsimp only [t49180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85150_ok]
  decide +kernel
def t49179 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t49179_ok : checkTreeNode 12 85 10 [1,3,7,0,2,0,6,9,8,0,5] [] [] t49179 = true := by
  decide +kernel
def t49178 : CertTree := (.conflictDup 0 3 4 6)
theorem t49178_ok : checkTreeNode 12 85 10 [1,3,7,0,2,9,6,0,8,0,5] [] [] t49178 = true := by
  decide +kernel
def t49177 : CertTree := (.conflictDup 0 3 3 5)
theorem t49177_ok : checkTreeNode 12 85 10 [1,3,7,9,2,0,6,0,8,0,5] [] [] t49177 = true := by
  decide +kernel
def t49176 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49176_ok : checkTreeNode 12 85 10 [1,3,7,0,2,0,6,0,8,0,5] [9] [] t49176 = true := by
  decide +kernel
def t49175 : CertTree := (.branch false t85145 [(2,t85146),(3,t85147),(6,t85148),(7,t85149)])
theorem t49175_ok : checkTreeNode 12 85 10 [1,3,0,0,2,6,0,0,9,7,5] [] [] t49175 = true := by
  dsimp only [t49175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85145_ok,t85146_ok,t85147_ok,t85148_ok,t85149_ok]
  decide +kernel
def t49174 : CertTree := (.branch false t85140 [(2,t85141),(3,t85142),(6,t85143),(8,t85144)])
theorem t49174_ok : checkTreeNode 12 85 10 [1,3,0,0,2,6,0,9,0,7,5] [] [] t49174 = true := by
  dsimp only [t49174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85140_ok,t85141_ok,t85142_ok,t85143_ok,t85144_ok]
  decide +kernel
def t49173 : CertTree := (.dual 9997 [(370,p 0xbae5a0e29061482913c718838c2),(741,p 0x5d3210710830d1c318818c2),(741,p 0x2e890838b1c318818c2)] [])
theorem t49173_ok : checkTreeNode 12 85 10 [1,3,0,0,2,6,9,0,0,7,5] [] [] t49173 = true := by
  decide +kernel
def t49172 : CertTree := (.dual 9997 [(294,p 0xbaeb94730a39441c83c618830c2),(294,p 0xbaea92730939439c834618830c2),(294,p 0x5d344739839ca1c318818c2),(294,p 0x5d33c739839ca1c318818c2),(883,p 0x4c842018c6)] [])
theorem t49172_ok : checkTreeNode 12 85 10 [1,3,0,9,2,6,0,0,0,7,5] [] [] t49172 = true := by
  decide +kernel
def t49171 : CertTree := (.conflictDup 1 3 9 11)
theorem t49171_ok : checkTreeNode 12 85 10 [1,3,9,0,2,6,0,0,0,7,5] [] [] t49171 = true := by
  decide +kernel
def t49170 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t49170_ok : checkTreeNode 12 85 10 [1,3,0,0,2,6,0,0,0,7,5] [9] [] t49170 = true := by
  decide +kernel
def t25349 : CertTree := (.branch false t49222 [(2,t49223),(3,t49224),(5,t49225),(6,t49226)])
theorem t25349_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,6,8,7,5] [] [] t25349 = true := by
  dsimp only [t25349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49222_ok,t49223_ok,t49224_ok,t49225_ok,t49226_ok]
  decide +kernel
def t25348 : CertTree := (.branch false t49217 [(2,t49218),(3,t49219),(5,t49220),(8,t49221)])
theorem t25348_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,8,6,0,7,5] [] [] t25348 = true := by
  dsimp only [t25348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49217_ok,t49218_ok,t49219_ok,t49220_ok,t49221_ok]
  decide +kernel
def t25347 : CertTree := (.branch false t49212 [(2,t49213),(3,t49214),(6,t49215),(8,t49216)])
theorem t25347_ok : checkTreeNode 12 85 9 [1,3,0,0,2,8,0,6,0,7,5] [] [] t25347 = true := by
  dsimp only [t25347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49212_ok,t49213_ok,t49214_ok,t49215_ok,t49216_ok]
  decide +kernel
def t25346 : CertTree := (.dual 9 [(1,p 0xb96941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t25346_ok : checkTreeNode 12 85 9 [1,3,0,8,2,0,0,6,0,7,5] [] [] t25346 = true := by
  decide +kernel
def t25345 : CertTree := (.conflictDup 0 3 9 11)
theorem t25345_ok : checkTreeNode 12 85 9 [1,3,8,0,2,0,0,6,0,7,5] [] [] t25345 = true := by
  decide +kernel
def t25344 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t25344_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,6,0,7,5] [8] [] t25344 = true := by
  decide +kernel
def t25343 : CertTree := (.conflictDup 7 9 9 11)
theorem t25343_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,6,7,8,5] [] [] t25343 = true := by
  decide +kernel
def t25342 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25342_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,8,6,7,0,5] [] [] t25342 = true := by
  decide +kernel
def t25341 : CertTree := (.branch false t49207 [(2,t49208),(3,t49209),(6,t49210),(9,t49211)])
theorem t25341_ok : checkTreeNode 12 85 9 [1,3,0,0,2,8,0,6,7,0,5] [] [] t25341 = true := by
  dsimp only [t25341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49207_ok,t49208_ok,t49209_ok,t49210_ok,t49211_ok]
  decide +kernel
def t25340 : CertTree := (.dual 10003 [(526,p 0x172d4916a4174c8314418834518828c2),(527,p 0x172d4916a41344731439882c518828c2),(526,p 0xa528318c),(2105,p 0x5294)] [])
theorem t25340_ok : checkTreeNode 12 85 9 [1,3,0,8,2,0,0,6,7,0,5] [] [] t25340 = true := by
  decide +kernel
def t25339 : CertTree := (.dual 9999 [(714,p 0x172d4916a4154c831468a41852082902),(238,p 0x172d4916a41344731468a41852082902),(715,p 0xb94a4913463142108),(714,p 0x16a50f3463142108)] [])
theorem t25339_ok : checkTreeNode 12 85 9 [1,3,8,0,2,0,0,6,7,0,5] [] [] t25339 = true := by
  decide +kernel
def t25338 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t25338_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,0,6,7,0,5] [8] [] t25338 = true := by
  decide +kernel
def t25337 : CertTree := (.advance 4 6 t49206)
theorem t25337_ok : checkTreeNode 12 85 9 [1,3,0,0,2,7,0,6,0,8,5] [] [] t25337 = true := by
  dsimp only [t25337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49206_ok]
  decide +kernel
def t25336 : CertTree := (.dual 10003 [(370,p 0x172d4916a4172ce614729134618830c2),(371,p 0x172d4916a41524e612728f34618830c2),(1111,p 0xa52818c6),(2222,p 0x5294)] [])
theorem t25336_ok : checkTreeNode 12 85 9 [1,3,0,0,2,7,0,6,8,0,5] [] [] t25336 = true := by
  decide +kernel
def t25335 : CertTree := (.dual 16 [(1,p 0x175cb4a05a4e292612929134518828c2),(2,p 0x2e992940b1c318818c2)] [])
theorem t25335_ok : checkTreeNode 12 85 9 [1,3,0,0,2,7,8,6,0,0,5] [] [] t25335 = true := by
  decide +kernel
def t25334 : CertTree := (.dual 9998 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t25334_ok : checkTreeNode 12 85 9 [1,3,0,8,2,7,0,6,0,0,5] [] [] t25334 = true := by
  decide +kernel
def t25333 : CertTree := (.dual 10005 [(556,p 0x175cb4a0992730839468c41862083102),(1111,p 0xba64a504473982108),(1111,p 0x2e992940739c2108),(1111,p 0xb92948739c2108)] [])
theorem t25333_ok : checkTreeNode 12 85 9 [1,3,8,0,2,7,0,6,0,0,5] [] [] t25333 = true := by
  decide +kernel
def t25332 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t25332_ok : checkTreeNode 12 85 9 [1,3,0,0,2,7,0,6,0,0,5] [8] [] t25332 = true := by
  decide +kernel
def t25331 : CertTree := (.branch false t49201 [(2,t49202),(3,t49203),(5,t49204),(7,t49205)])
theorem t25331_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,6,0,8,7,5] [] [] t25331 = true := by
  dsimp only [t25331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49201_ok,t49202_ok,t49203_ok,t49204_ok,t49205_ok]
  decide +kernel
def t25330 : CertTree := (.branch false t49196 [(2,t49197),(3,t49198),(5,t49199),(8,t49200)])
theorem t25330_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,6,8,0,7,5] [] [] t25330 = true := by
  dsimp only [t25330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49196_ok,t49197_ok,t49198_ok,t49199_ok,t49200_ok]
  decide +kernel
def t25329 : CertTree := (.dual 9997 [(526,p 0xbae5a0e29061482913c618830c2),(1053,p 0x2e890838b1c318818c2)] [])
theorem t25329_ok : checkTreeNode 12 85 9 [1,3,0,0,2,8,6,0,0,7,5] [] [] t25329 = true := by
  decide +kernel
def t25328 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t25328_ok : checkTreeNode 12 85 9 [1,3,0,8,2,0,6,0,0,7,5] [] [] t25328 = true := by
  decide +kernel
def t25327 : CertTree := (.conflictDup 0 3 9 11)
theorem t25327_ok : checkTreeNode 12 85 9 [1,3,8,0,2,0,6,0,0,7,5] [] [] t25327 = true := by
  decide +kernel
def t25326 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t25326_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,6,0,0,7,5] [8] [] t25326 = true := by
  decide +kernel
def t25325 : CertTree := (.branch false t49191 [(2,t49192),(3,t49193),(5,t49194),(7,t49195)])
theorem t25325_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,6,0,7,8,5] [] [] t25325 = true := by
  dsimp only [t25325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49191_ok,t49192_ok,t49193_ok,t49194_ok,t49195_ok]
  decide +kernel
def t25324 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25324_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,6,8,7,0,5] [] [] t25324 = true := by
  decide +kernel
def t25323 : CertTree := (.dual 10002 [(217,p 0x172d492e5a0e2d061682933c718838c2),(218,p 0x172d492e5a0e29061482933c618830c2),(1304,p 0x5cb524890838b1c318818c2)] [])
theorem t25323_ok : checkTreeNode 12 85 9 [1,3,0,0,2,8,6,0,7,0,5] [] [] t25323 = true := by
  decide +kernel
def t25322 : CertTree := (.dual 4999 [(345,p 0x172d492e5a0e4c8314398834518828c2),(172,p 0x172d492e4a0e44731439882c518828c2),(345,p 0xa528318c),(862,p 0x5294)] [])
theorem t25322_ok : checkTreeNode 12 85 9 [1,3,0,8,2,0,6,0,7,0,5] [] [] t25322 = true := by
  decide +kernel
def t25321 : CertTree := (.branch false t49186 [(3,t49187),(5,t49188),(7,t49189),(9,t49190)])
theorem t25321_ok : checkTreeNode 12 85 9 [1,3,8,0,2,0,6,0,7,0,5] [] [] t25321 = true := by
  dsimp only [t25321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49186_ok,t49187_ok,t49188_ok,t49189_ok,t49190_ok]
  decide +kernel
def t25320 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t25320_ok : checkTreeNode 12 85 9 [1,3,0,0,2,0,6,0,7,0,5] [8] [] t25320 = true := by
  decide +kernel
def t25319 : CertTree := (.branch false t49181 [(3,t49182),(5,t49183),(7,t49184),(8,t49185)])
theorem t25319_ok : checkTreeNode 12 85 9 [1,3,7,0,2,0,6,0,0,8,5] [] [] t25319 = true := by
  dsimp only [t25319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49181_ok,t49182_ok,t49183_ok,t49184_ok,t49185_ok]
  decide +kernel
def t25318 : CertTree := (.branch false t49176 [(3,t49177),(5,t49178),(7,t49179),(9,t49180)])
theorem t25318_ok : checkTreeNode 12 85 9 [1,3,7,0,2,0,6,0,8,0,5] [] [] t25318 = true := by
  dsimp only [t25318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49176_ok,t49177_ok,t49178_ok,t49179_ok,t49180_ok]
  decide +kernel
def t25317 : CertTree := (.dual 11 [(1,p 0x175cb4a0524e44831468a41852082902),(1,p 0xba64a503c63142108),(1,p 0xb9294863182108)] [])
theorem t25317_ok : checkTreeNode 12 85 9 [1,3,7,0,2,0,6,8,0,0,5] [] [] t25317 = true := by
  decide +kernel
def t25316 : CertTree := (.conflictDup 1 3 4 6)
theorem t25316_ok : checkTreeNode 12 85 9 [1,3,7,0,2,8,6,0,0,0,5] [] [] t25316 = true := by
  decide +kernel
def t25315 : CertTree := (.conflictDup 1 3 3 5)
theorem t25315_ok : checkTreeNode 12 85 9 [1,3,7,8,2,0,6,0,0,0,5] [] [] t25315 = true := by
  decide +kernel
def t25314 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t25314_ok : checkTreeNode 12 85 9 [1,3,7,0,2,0,6,0,0,0,5] [8] [] t25314 = true := by
  decide +kernel
def t25313 : CertTree := (.branch false t49170 [(2,t49171),(3,t49172),(6,t49173),(7,t49174),(8,t49175)])
theorem t25313_ok : checkTreeNode 12 85 9 [1,3,0,0,2,6,0,0,0,7,5] [] [] t25313 = true := by
  dsimp only [t25313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49170_ok,t49171_ok,t49172_ok,t49173_ok,t49174_ok,t49175_ok]
  decide +kernel
def t12377 : CertTree := (.branch false t25344 [(2,t25345),(3,t25346),(5,t25347),(6,t25348),(8,t25349)])
theorem t12377_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,0,6,0,7,5] [] [] t12377 = true := by
  dsimp only [t12377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25344_ok,t25345_ok,t25346_ok,t25347_ok,t25348_ok,t25349_ok]
  decide +kernel
def t12376 : CertTree := (.branch false t25338 [(2,t25339),(3,t25340),(5,t25341),(6,t25342),(9,t25343)])
theorem t12376_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,0,6,7,0,5] [] [] t12376 = true := by
  dsimp only [t12376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25338_ok,t25339_ok,t25340_ok,t25341_ok,t25342_ok,t25343_ok]
  decide +kernel
def t12375 : CertTree := (.dual 10003 [(455,p 0x2eb96940b49c992628f34518828c2),(454,p 0x2eb96940a49c890628d2c518828c2),(455,p 0x175494a078e628b1c318818c2)] [])
theorem t12375_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,7,6,0,0,5] [] [] t12375 = true := by
  decide +kernel
def t12374 : CertTree := (.branch false t25332 [(2,t25333),(3,t25334),(6,t25335),(8,t25336),(9,t25337)])
theorem t12374_ok : checkTreeNode 12 85 8 [1,3,0,0,2,7,0,6,0,0,5] [] [] t12374 = true := by
  dsimp only [t12374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25332_ok,t25333_ok,t25334_ok,t25335_ok,t25336_ok,t25337_ok]
  decide +kernel
def t12373 : CertTree := (.dual 10000 [(615,p 0x2eb9694174c8314418834518828c2),(308,p 0x2eb96941344731431882c518828c2),(154,p 0x2eb96941344631431882c418820c2),(615,p 0x5c94a4318c)] [])
theorem t12373_ok : checkTreeNode 12 85 8 [1,3,0,7,2,0,0,6,0,0,5] [] [] t12373 = true := by
  decide +kernel
def t12372 : CertTree := (.dual 9 [(1,p 0x2eb96941344831468a41852082902),(2,p 0x1525291e318c)] [])
theorem t12372_ok : checkTreeNode 12 85 8 [1,3,7,0,2,0,0,6,0,0,5] [] [] t12372 = true := by
  decide +kernel
def t12371 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t12371_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,0,6,0,0,5] [7] [] t12371 = true := by
  decide +kernel
def t12370 : CertTree := (.branch false t25326 [(2,t25327),(3,t25328),(5,t25329),(7,t25330),(8,t25331)])
theorem t12370_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,6,0,0,7,5] [] [] t12370 = true := by
  dsimp only [t12370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25326_ok,t25327_ok,t25328_ok,t25329_ok,t25330_ok,t25331_ok]
  decide +kernel
def t12369 : CertTree := (.branch false t25320 [(2,t25321),(3,t25322),(5,t25323),(7,t25324),(9,t25325)])
theorem t12369_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,6,0,7,0,5] [] [] t12369 = true := by
  dsimp only [t12369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25320_ok,t25321_ok,t25322_ok,t25323_ok,t25324_ok,t25325_ok]
  decide +kernel
def t12368 : CertTree := (.dual 10003 [(455,p 0x2eb96940b49c992628f34518828c2),(454,p 0x2eb96940a49c890628d2c518828c2),(455,p 0x175494a078e628b1c318818c2)] [])
theorem t12368_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,6,7,0,0,5] [] [] t12368 = true := by
  decide +kernel
def t12367 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d061482933c718838c2),(1250,p 0xbae890838b1c318818c2)] [])
theorem t12367_ok : checkTreeNode 12 85 8 [1,3,0,0,2,7,6,0,0,0,5] [] [] t12367 = true := by
  decide +kernel
def t12366 : CertTree := (.dual 10003 [(625,p 0x2ebae5a0e4c8314418834518828c2),(417,p 0x2ebaa4a0e44731439882c518828c2),(208,p 0x5c94a4318c),(1042,p 0x2a4a52)] [])
theorem t12366_ok : checkTreeNode 12 85 8 [1,3,0,7,2,0,6,0,0,0,5] [] [] t12366 = true := by
  decide +kernel
def t12365 : CertTree := (.branch false t25314 [(3,t25315),(5,t25316),(7,t25317),(8,t25318),(9,t25319)])
theorem t12365_ok : checkTreeNode 12 85 8 [1,3,7,0,2,0,6,0,0,0,5] [] [] t12365 = true := by
  dsimp only [t12365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25314_ok,t25315_ok,t25316_ok,t25317_ok,t25318_ok,t25319_ok]
  decide +kernel
def t12364 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t12364_ok : checkTreeNode 12 85 8 [1,3,0,0,2,0,6,0,0,0,5] [7] [] t12364 = true := by
  decide +kernel
def t12363 : CertTree := (.advance 4 6 t25313)
theorem t12363_ok : checkTreeNode 12 85 8 [1,3,0,0,2,6,0,0,0,7,5] [] [] t12363 = true := by
  dsimp only [t12363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25313_ok]
  decide +kernel
def t12362 : CertTree := (.dual 10005 [(556,p 0x2e5a925d524e612728f34618830c2),(555,p 0x2e5a924d11ce60e728d1c318818c2),(556,p 0x2e5a924cf1ce60e728b1c318818c2),(1111,p 0xa5284210),(555,p 0x5294)] [])
theorem t12362_ok : checkTreeNode 12 85 8 [1,3,0,0,2,6,0,0,7,0,5] [] [] t12362 = true := by
  decide +kernel
def t12361 : CertTree := (.dual 10003 [(667,p 0x2eb96941524e612728f34618830c2),(666,p 0x2ea9294111ce60e728b1c318818c2),(1334,p 0x2a4a52)] [])
theorem t12361_ok : checkTreeNode 12 85 8 [1,3,0,0,2,6,0,7,0,0,5] [] [] t12361 = true := by
  decide +kernel
def t12360 : CertTree := (.dual 9999 [(476,p 0x2ebae5a0e2d061482913c718838c2),(476,p 0xbae990838b1c318818c2),(477,p 0xbae890838b1c318818c2)] [])
theorem t12360_ok : checkTreeNode 12 85 8 [1,3,0,0,2,6,7,0,0,0,5] [] [] t12360 = true := by
  decide +kernel
def t12359 : CertTree := (.dual 10001 [(455,p 0x2ebaea92730839441c834618830c2),(454,p 0x2ebae990730839439c834518828c2),(1364,p 0x2e9a239ce),(1363,p 0x2a4a52)] [])
theorem t12359_ok : checkTreeNode 12 85 8 [1,3,0,7,2,6,0,0,0,0,5] [] [] t12359 = true := by
  decide +kernel
def t12358 : CertTree := (.dual 20 [(1,p 0x2ebae992730839478c41862083102),(7,p 0x5d344739c2108),(4,p 0x9a239ce)] [])
theorem t12358_ok : checkTreeNode 12 85 8 [1,3,7,0,2,6,0,0,0,0,5] [] [] t12358 = true := by
  decide +kernel
def t12357 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t12357_ok : checkTreeNode 12 85 8 [1,3,0,0,2,6,0,0,0,0,5] [7] [] t12357 = true := by
  decide +kernel
def t5247 : CertTree := (.branch false t12371 [(2,t12372),(3,t12373),(5,t12374),(6,t12375),(8,t12376),(9,t12377)])
theorem t5247_ok : checkTreeNode 12 85 7 [1,3,0,0,2,0,0,6,0,0,5] [] [] t5247 = true := by
  dsimp only [t5247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12371_ok,t12372_ok,t12373_ok,t12374_ok,t12375_ok,t12376_ok,t12377_ok]
  decide +kernel
def t5246 : CertTree := (.branch false t12364 [(2,t12365),(3,t12366),(5,t12367),(7,t12368),(8,t12369),(9,t12370)])
theorem t5246_ok : checkTreeNode 12 85 7 [1,3,0,0,2,0,6,0,0,0,5] [] [] t5246 = true := by
  dsimp only [t5246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12364_ok,t12365_ok,t12366_ok,t12367_ok,t12368_ok,t12369_ok,t12370_ok]
  decide +kernel
def t5245 : CertTree := (.branch false t12357 [(2,t12358),(3,t12359),(6,t12360),(7,t12361),(8,t12362),(9,t12363)])
theorem t5245_ok : checkTreeNode 12 85 7 [1,3,0,0,2,6,0,0,0,0,5] [] [] t5245 = true := by
  dsimp only [t5245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12357_ok,t12358_ok,t12359_ok,t12360_ok,t12361_ok,t12362_ok,t12363_ok]
  decide +kernel
end Pure12L85
