import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t191156 : CertTree := (.conflictDup 4 6 7 9)
theorem t191156_ok : checkTreeNode 12 85 14 [1,7,0,4,13,6,12,10,9,2,3] [] [] t191156 = true := by
  decide +kernel
def t191155 : CertTree := (.conflictDup 1 4 7 11)
theorem t191155_ok : checkTreeNode 12 85 14 [1,7,13,4,0,6,12,10,9,2,3] [] [] t191155 = true := by
  decide +kernel
def t191154 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191154_ok : checkTreeNode 12 85 14 [1,7,0,4,0,6,12,10,9,2,3] [13] [] t191154 = true := by
  decide +kernel
def t191153 : CertTree := (.conflictDup 5 7 7 9)
theorem t191153_ok : checkTreeNode 12 85 14 [1,7,0,4,12,6,13,10,9,2,3] [] [] t191153 = true := by
  decide +kernel
def t191152 : CertTree := (.conflictDup 1 4 7 11)
theorem t191152_ok : checkTreeNode 12 85 14 [1,7,13,4,12,6,0,10,9,2,3] [] [] t191152 = true := by
  decide +kernel
def t191151 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t191151_ok : checkTreeNode 12 85 14 [1,7,0,4,12,6,0,10,9,2,3] [13] [] t191151 = true := by
  decide +kernel
def t191150 : CertTree := (.conflictDup 3 6 7 10)
theorem t191150_ok : checkTreeNode 12 85 14 [1,7,0,4,13,6,10,12,9,2,3] [] [] t191150 = true := by
  decide +kernel
def t191149 : CertTree := (.conflictDup 0 3 7 9)
theorem t191149_ok : checkTreeNode 12 85 14 [1,7,13,4,0,6,10,12,9,2,3] [] [] t191149 = true := by
  decide +kernel
def t191148 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191148_ok : checkTreeNode 12 85 14 [1,7,0,4,0,6,10,12,9,2,3] [13] [] t191148 = true := by
  decide +kernel
def t191147 : CertTree := (.conflictDup 4 6 7 9)
theorem t191147_ok : checkTreeNode 12 85 14 [1,7,0,4,13,6,11,9,10,2,3] [] [] t191147 = true := by
  decide +kernel
def t191146 : CertTree := (.conflictDup 1 4 7 11)
theorem t191146_ok : checkTreeNode 12 85 14 [1,7,13,4,0,6,11,9,10,2,3] [] [] t191146 = true := by
  decide +kernel
def t191145 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191145_ok : checkTreeNode 12 85 14 [1,7,0,4,0,6,11,9,10,2,3] [13] [] t191145 = true := by
  decide +kernel
def t190939 : CertTree := (.conflictDup 1 3 8 11)
theorem t190939_ok : checkTreeNode 12 85 14 [1,8,11,10,5,7,0,3,13,2,4] [] [] t190939 = true := by
  decide +kernel
def t190938 : CertTree := (.conflictDup 0 3 5 7)
theorem t190938_ok : checkTreeNode 12 85 14 [1,8,11,10,5,7,13,3,0,2,4] [] [] t190938 = true := by
  decide +kernel
def t190937 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t190937_ok : checkTreeNode 12 85 14 [1,8,11,10,5,7,0,3,0,2,4] [13] [] t190937 = true := by
  decide +kernel
def t190936 : CertTree := (.conflictDup 0 3 8 11)
theorem t190936_ok : checkTreeNode 12 85 14 [1,8,10,11,5,7,0,3,13,2,4] [] [] t190936 = true := by
  decide +kernel
def t190935 : CertTree := (.conflictDup 3 5 6 8)
theorem t190935_ok : checkTreeNode 12 85 14 [1,8,10,11,5,7,13,3,0,2,4] [] [] t190935 = true := by
  decide +kernel
def t190934 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t190934_ok : checkTreeNode 12 85 14 [1,8,10,11,5,7,0,3,0,2,4] [13] [] t190934 = true := by
  decide +kernel
def t166335 : CertTree := (.dual 10000 [(60,p 0x1e39481ca3162882),(181,p 0x1e39481ca3122082),(1205,p 0x1e314814a3122082),(120,p 0xd14a4122082),(121,p 0x14a50e1882)] [])
theorem t166335_ok : checkTreeNode 12 85 13 [1,0,7,4,0,6,9,12,8,2,3] [] [] t166335 = true := by
  decide +kernel
def t166334 : CertTree := (.dual 10001 [(60,p 0x2e4a0e2106162882),(1145,p 0x2e4a0e2106122082),(60,p 0x2a4a0e2106122082),(181,p 0x26420e2106122082),(120,p 0x112107122082),(121,p 0x1121070e1882)] [])
theorem t166334_ok : checkTreeNode 12 85 13 [1,0,7,4,12,6,9,0,8,2,3] [] [] t166334 = true := by
  decide +kernel
def t166333 : CertTree := (.conflictDup 0 2 8 11)
theorem t166333_ok : checkTreeNode 12 85 13 [1,12,7,4,0,6,9,0,8,2,3] [] [] t166333 = true := by
  decide +kernel
def t166332 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t166332_ok : checkTreeNode 12 85 13 [1,0,7,4,0,6,9,0,8,2,3] [12] [] t166332 = true := by
  decide +kernel
def t166331 : CertTree := (.branch false t191154 [(2,t191155),(4,t191156)])
theorem t166331_ok : checkTreeNode 12 85 13 [1,7,0,4,0,6,12,10,9,2,3] [] [] t166331 = true := by
  dsimp only [t166331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191154_ok,t191155_ok,t191156_ok]
  decide +kernel
def t166330 : CertTree := (.branch false t191151 [(2,t191152),(6,t191153)])
theorem t166330_ok : checkTreeNode 12 85 13 [1,7,0,4,12,6,0,10,9,2,3] [] [] t166330 = true := by
  dsimp only [t166330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191151_ok,t191152_ok,t191153_ok]
  decide +kernel
def t166329 : CertTree := (.conflictDup 0 4 7 11)
theorem t166329_ok : checkTreeNode 12 85 13 [1,7,12,4,0,6,0,10,9,2,3] [] [] t166329 = true := by
  decide +kernel
def t166328 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t166328_ok : checkTreeNode 12 85 13 [1,7,0,4,0,6,0,10,9,2,3] [12] [] t166328 = true := by
  decide +kernel
def t166327 : CertTree := (.branch false t191148 [(2,t191149),(4,t191150)])
theorem t166327_ok : checkTreeNode 12 85 13 [1,7,0,4,0,6,10,12,9,2,3] [] [] t166327 = true := by
  dsimp only [t166327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191148_ok,t191149_ok,t191150_ok]
  decide +kernel
def t166326 : CertTree := (.conflictDup 3 5 5 7)
theorem t166326_ok : checkTreeNode 12 85 13 [1,7,0,4,12,6,10,0,9,2,3] [] [] t166326 = true := by
  decide +kernel
def t166325 : CertTree := (.conflictDup 2 4 5 7)
theorem t166325_ok : checkTreeNode 12 85 13 [1,7,12,4,0,6,10,0,9,2,3] [] [] t166325 = true := by
  decide +kernel
def t166324 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t166324_ok : checkTreeNode 12 85 13 [1,7,0,4,0,6,10,0,9,2,3] [12] [] t166324 = true := by
  decide +kernel
def t166323 : CertTree := (.branch false t191145 [(2,t191146),(4,t191147)])
theorem t166323_ok : checkTreeNode 12 85 13 [1,7,0,4,0,6,11,9,10,2,3] [] [] t166323 = true := by
  dsimp only [t166323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191145_ok,t191146_ok,t191147_ok]
  decide +kernel
def t166322 : CertTree := (.conflictDup 4 6 8 11)
theorem t166322_ok : checkTreeNode 12 85 13 [1,7,0,4,11,6,10,9,12,2,3] [] [] t166322 = true := by
  decide +kernel
def t166321 : CertTree := (.conflictDup 1 3 6 8)
theorem t166321_ok : checkTreeNode 12 85 13 [1,7,12,4,11,6,10,9,0,2,3] [] [] t166321 = true := by
  decide +kernel
def t166320 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166320_ok : checkTreeNode 12 85 13 [1,7,0,4,11,6,10,9,0,2,3] [12] [] t166320 = true := by
  decide +kernel
def t166319 : CertTree := (.conflictDup 3 5 8 11)
theorem t166319_ok : checkTreeNode 12 85 13 [1,7,0,4,12,6,9,10,11,2,3] [] [] t166319 = true := by
  decide +kernel
def t166318 : CertTree := (.conflictDup 2 4 8 11)
theorem t166318_ok : checkTreeNode 12 85 13 [1,7,12,4,0,6,9,10,11,2,3] [] [] t166318 = true := by
  decide +kernel
def t166317 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t166317_ok : checkTreeNode 12 85 13 [1,7,0,4,0,6,9,10,11,2,3] [12] [] t166317 = true := by
  decide +kernel
def t166316 : CertTree := (.conflictDup 1 4 6 8)
theorem t166316_ok : checkTreeNode 12 85 13 [1,7,10,4,0,6,9,12,11,2,3] [] [] t166316 = true := by
  decide +kernel
def t166315 : CertTree := (.conflictDup 3 5 8 11)
theorem t166315_ok : checkTreeNode 12 85 13 [1,7,10,4,12,6,9,0,11,2,3] [] [] t166315 = true := by
  decide +kernel
def t166314 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t166314_ok : checkTreeNode 12 85 13 [1,7,10,4,0,6,9,0,11,2,3] [12] [] t166314 = true := by
  decide +kernel
def t166313 : CertTree := (.conflictDup 1 3 8 11)
theorem t166313_ok : checkTreeNode 12 85 13 [1,7,10,4,0,6,9,11,12,2,3] [] [] t166313 = true := by
  decide +kernel
def t166312 : CertTree := (.conflictDup 2 5 5 8)
theorem t166312_ok : checkTreeNode 12 85 13 [1,7,10,4,12,6,9,11,0,2,3] [] [] t166312 = true := by
  decide +kernel
def t166311 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t166311_ok : checkTreeNode 12 85 13 [1,7,10,4,0,6,9,11,0,2,3] [12] [] t166311 = true := by
  decide +kernel
def t166310 : CertTree := (.conflictDup 5 7 8 11)
theorem t166310_ok : checkTreeNode 12 85 13 [1,7,0,4,9,6,11,10,12,2,3] [] [] t166310 = true := by
  decide +kernel
def t166309 : CertTree := (.conflictDup 1 3 3 6)
theorem t166309_ok : checkTreeNode 12 85 13 [1,7,12,4,9,6,11,10,0,2,3] [] [] t166309 = true := by
  decide +kernel
def t166308 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166308_ok : checkTreeNode 12 85 13 [1,7,0,4,9,6,11,10,0,2,3] [12] [] t166308 = true := by
  decide +kernel
def t166307 : CertTree := (.conflictDup 4 7 7 10)
theorem t166307_ok : checkTreeNode 12 85 13 [1,7,0,4,9,6,10,11,12,2,3] [] [] t166307 = true := by
  decide +kernel
def t166306 : CertTree := (.conflictDup 2 4 5 7)
theorem t166306_ok : checkTreeNode 12 85 13 [1,7,12,4,9,6,10,11,0,2,3] [] [] t166306 = true := by
  decide +kernel
def t166305 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166305_ok : checkTreeNode 12 85 13 [1,7,0,4,9,6,10,11,0,2,3] [12] [] t166305 = true := by
  decide +kernel
def t166001 : CertTree := (.conflictDup 5 7 8 11)
theorem t166001_ok : checkTreeNode 12 85 13 [1,8,0,0,5,11,7,3,12,2,4] [] [] t166001 = true := by
  decide +kernel
def t166000 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t166000_ok : checkTreeNode 12 85 13 [1,8,0,12,5,11,7,3,0,2,4] [] [] t166000 = true := by
  decide +kernel
def t165999 : CertTree := (.conflictDup 0 3 5 8)
theorem t165999_ok : checkTreeNode 12 85 13 [1,8,12,0,5,11,7,3,0,2,4] [] [] t165999 = true := by
  decide +kernel
def t165998 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t165998_ok : checkTreeNode 12 85 13 [1,8,0,0,5,11,7,3,0,2,4] [12] [] t165998 = true := by
  decide +kernel
def t165997 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t165997_ok : checkTreeNode 12 85 13 [1,8,11,0,5,0,7,3,12,2,4] [] [] t165997 = true := by
  decide +kernel
def t165996 : CertTree := (.conflictDup 1 3 5 7)
theorem t165996_ok : checkTreeNode 12 85 13 [1,8,11,0,5,12,7,3,0,2,4] [] [] t165996 = true := by
  decide +kernel
def t165995 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988)] [])
theorem t165995_ok : checkTreeNode 12 85 13 [1,8,11,12,5,0,7,3,0,2,4] [] [] t165995 = true := by
  decide +kernel
def t165994 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t165994_ok : checkTreeNode 12 85 13 [1,8,11,0,5,0,7,3,0,2,4] [12] [] t165994 = true := by
  decide +kernel
def t165993 : CertTree := (.branch false t190937 [(6,t190938),(8,t190939)])
theorem t165993_ok : checkTreeNode 12 85 13 [1,8,11,10,5,7,0,3,0,2,4] [] [] t165993 = true := by
  dsimp only [t165993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190937_ok,t190938_ok,t190939_ok]
  decide +kernel
def t165992 : CertTree := (.branch false t190934 [(6,t190935),(8,t190936)])
theorem t165992_ok : checkTreeNode 12 85 13 [1,8,10,11,5,7,0,3,0,2,4] [] [] t165992 = true := by
  dsimp only [t165992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190934_ok,t190935_ok,t190936_ok]
  decide +kernel
def t130306 : CertTree := (.branch false t166332 [(1,t166333),(4,t166334),(7,t166335)])
theorem t130306_ok : checkTreeNode 12 85 12 [1,0,7,4,0,6,9,0,8,2,3] [] [] t130306 = true := by
  dsimp only [t130306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166332_ok,t166333_ok,t166334_ok,t166335_ok]
  decide +kernel
def t130305 : CertTree := (.branch false t166328 [(2,t166329),(4,t166330),(6,t166331)])
theorem t130305_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,0,10,9,2,3] [] [] t130305 = true := by
  dsimp only [t130305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166328_ok,t166329_ok,t166330_ok,t166331_ok]
  decide +kernel
def t130304 : CertTree := (.branch false t166324 [(2,t166325),(4,t166326),(7,t166327)])
theorem t130304_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,10,0,9,2,3] [] [] t130304 = true := by
  dsimp only [t130304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166324_ok,t166325_ok,t166326_ok,t166327_ok]
  decide +kernel
def t130303 : CertTree := (.advance 8 10 t166323)
theorem t130303_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,11,9,10,2,3] [] [] t130303 = true := by
  dsimp only [t130303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166323_ok]
  decide +kernel
def t130302 : CertTree := (.conflictDup 3 5 8 11)
theorem t130302_ok : checkTreeNode 12 85 12 [1,7,0,4,11,6,0,9,10,2,3] [] [] t130302 = true := by
  decide +kernel
def t130301 : CertTree := (.conflictDup 2 4 8 11)
theorem t130301_ok : checkTreeNode 12 85 12 [1,7,11,4,0,6,0,9,10,2,3] [] [] t130301 = true := by
  decide +kernel
def t130300 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t130300_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,0,9,10,2,3] [11] [] t130300 = true := by
  decide +kernel
def t130299 : CertTree := (.conflictDup 5 7 8 11)
theorem t130299_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,10,9,11,2,3] [] [] t130299 = true := by
  decide +kernel
def t130298 : CertTree := (.branch false t166320 [(2,t166321),(8,t166322)])
theorem t130298_ok : checkTreeNode 12 85 12 [1,7,0,4,11,6,10,9,0,2,3] [] [] t130298 = true := by
  dsimp only [t130298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166320_ok,t166321_ok,t166322_ok]
  decide +kernel
def t130297 : CertTree := (.conflictDup 0 3 6 8)
theorem t130297_ok : checkTreeNode 12 85 12 [1,7,11,4,0,6,10,9,0,2,3] [] [] t130297 = true := by
  decide +kernel
def t130296 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130296_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,10,9,0,2,3] [11] [] t130296 = true := by
  decide +kernel
def t130295 : CertTree := (.conflictDup 4 6 8 11)
theorem t130295_ok : checkTreeNode 12 85 12 [1,7,0,4,10,6,0,9,11,2,3] [] [] t130295 = true := by
  decide +kernel
def t130294 : CertTree := (.conflictDup 3 6 6 8)
theorem t130294_ok : checkTreeNode 12 85 12 [1,7,0,4,10,6,11,9,0,2,3] [] [] t130294 = true := by
  decide +kernel
def t130293 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t130293_ok : checkTreeNode 12 85 12 [1,7,11,4,10,6,0,9,0,2,3] [] [] t130293 = true := by
  decide +kernel
def t130292 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130292_ok : checkTreeNode 12 85 12 [1,7,0,4,10,6,0,9,0,2,3] [11] [] t130292 = true := by
  decide +kernel
def t130291 : CertTree := (.conflictDup 0 4 7 10)
theorem t130291_ok : checkTreeNode 12 85 12 [1,7,10,4,0,6,0,9,11,2,3] [] [] t130291 = true := by
  decide +kernel
def t130290 : CertTree := (.conflictDup 1 3 5 7)
theorem t130290_ok : checkTreeNode 12 85 12 [1,7,10,4,0,6,11,9,0,2,3] [] [] t130290 = true := by
  decide +kernel
def t130289 : CertTree := (.conflictDup 1 3 4 6)
theorem t130289_ok : checkTreeNode 12 85 12 [1,7,10,4,11,6,0,9,0,2,3] [] [] t130289 = true := by
  decide +kernel
def t130288 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t130288_ok : checkTreeNode 12 85 12 [1,7,10,4,0,6,0,9,0,2,3] [11] [] t130288 = true := by
  decide +kernel
def t130287 : CertTree := (.branch false t166317 [(2,t166318),(4,t166319)])
theorem t130287_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,9,10,11,2,3] [] [] t130287 = true := by
  dsimp only [t130287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166317_ok,t166318_ok,t166319_ok]
  decide +kernel
def t130286 : CertTree := (.conflictDup 3 5 5 7)
theorem t130286_ok : checkTreeNode 12 85 12 [1,7,0,4,11,6,9,10,0,2,3] [] [] t130286 = true := by
  decide +kernel
def t130285 : CertTree := (.conflictDup 0 3 6 8)
theorem t130285_ok : checkTreeNode 12 85 12 [1,7,11,4,0,6,9,10,0,2,3] [] [] t130285 = true := by
  decide +kernel
def t130284 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130284_ok : checkTreeNode 12 85 12 [1,7,0,4,0,6,9,10,0,2,3] [11] [] t130284 = true := by
  decide +kernel
def t130283 : CertTree := (.conflictDup 4 6 8 11)
theorem t130283_ok : checkTreeNode 12 85 12 [1,7,0,4,10,6,9,0,11,2,3] [] [] t130283 = true := by
  decide +kernel
def t130282 : CertTree := (.conflictDup 3 6 6 8)
theorem t130282_ok : checkTreeNode 12 85 12 [1,7,0,4,10,6,9,11,0,2,3] [] [] t130282 = true := by
  decide +kernel
def t130281 : CertTree := (.conflictDup 2 4 5 7)
theorem t130281_ok : checkTreeNode 12 85 12 [1,7,11,4,10,6,9,0,0,2,3] [] [] t130281 = true := by
  decide +kernel
def t130280 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130280_ok : checkTreeNode 12 85 12 [1,7,0,4,10,6,9,0,0,2,3] [11] [] t130280 = true := by
  decide +kernel
def t130279 : CertTree := (.branch false t166314 [(4,t166315),(7,t166316)])
theorem t130279_ok : checkTreeNode 12 85 12 [1,7,10,4,0,6,9,0,11,2,3] [] [] t130279 = true := by
  dsimp only [t130279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166314_ok,t166315_ok,t166316_ok]
  decide +kernel
def t130278 : CertTree := (.branch false t166311 [(4,t166312),(8,t166313)])
theorem t130278_ok : checkTreeNode 12 85 12 [1,7,10,4,0,6,9,11,0,2,3] [] [] t130278 = true := by
  dsimp only [t130278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166311_ok,t166312_ok,t166313_ok]
  decide +kernel
def t130277 : CertTree := (.conflictDup 3 5 5 7)
theorem t130277_ok : checkTreeNode 12 85 12 [1,7,10,4,11,6,9,0,0,2,3] [] [] t130277 = true := by
  decide +kernel
def t130276 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t130276_ok : checkTreeNode 12 85 12 [1,7,10,4,0,6,9,0,0,2,3] [11] [] t130276 = true := by
  decide +kernel
def t130275 : CertTree := (.conflictDup 3 5 8 10)
theorem t130275_ok : checkTreeNode 12 85 12 [1,7,0,4,9,6,0,10,11,2,3] [] [] t130275 = true := by
  decide +kernel
def t130274 : CertTree := (.branch false t166308 [(2,t166309),(8,t166310)])
theorem t130274_ok : checkTreeNode 12 85 12 [1,7,0,4,9,6,11,10,0,2,3] [] [] t130274 = true := by
  dsimp only [t130274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166308_ok,t166309_ok,t166310_ok]
  decide +kernel
def t130273 : CertTree := (.conflictDup 2 4 4 6)
theorem t130273_ok : checkTreeNode 12 85 12 [1,7,11,4,9,6,0,10,0,2,3] [] [] t130273 = true := by
  decide +kernel
def t130272 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130272_ok : checkTreeNode 12 85 12 [1,7,0,4,9,6,0,10,0,2,3] [11] [] t130272 = true := by
  decide +kernel
def t130271 : CertTree := (.conflictDup 5 7 8 11)
theorem t130271_ok : checkTreeNode 12 85 12 [1,7,0,4,9,6,10,0,11,2,3] [] [] t130271 = true := by
  decide +kernel
def t130270 : CertTree := (.branch false t166305 [(2,t166306),(8,t166307)])
theorem t130270_ok : checkTreeNode 12 85 12 [1,7,0,4,9,6,10,11,0,2,3] [] [] t130270 = true := by
  dsimp only [t130270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166305_ok,t166306_ok,t166307_ok]
  decide +kernel
def t130269 : CertTree := (.conflictDup 2 4 4 6)
theorem t130269_ok : checkTreeNode 12 85 12 [1,7,11,4,9,6,10,0,0,2,3] [] [] t130269 = true := by
  decide +kernel
def t130268 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130268_ok : checkTreeNode 12 85 12 [1,7,0,4,9,6,10,0,0,2,3] [11] [] t130268 = true := by
  decide +kernel
def t130267 : CertTree := (.conflictDup 1 3 8 11)
theorem t130267_ok : checkTreeNode 12 85 12 [1,7,9,4,0,6,0,10,11,2,3] [] [] t130267 = true := by
  decide +kernel
def t130266 : CertTree := (.conflictDup 0 4 6 8)
theorem t130266_ok : checkTreeNode 12 85 12 [1,7,9,4,0,6,11,10,0,2,3] [] [] t130266 = true := by
  decide +kernel
def t130265 : CertTree := (.conflictDup 0 3 4 6)
theorem t130265_ok : checkTreeNode 12 85 12 [1,7,9,4,11,6,0,10,0,2,3] [] [] t130265 = true := by
  decide +kernel
def t130264 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t130264_ok : checkTreeNode 12 85 12 [1,7,9,4,0,6,0,10,0,2,3] [11] [] t130264 = true := by
  decide +kernel
def t129801 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t129801_ok : checkTreeNode 12 85 12 [1,8,0,0,5,0,7,3,11,2,4] [] [] t129801 = true := by
  decide +kernel
def t129800 : CertTree := (.branch false t165998 [(2,t165999),(3,t166000),(8,t166001)])
theorem t129800_ok : checkTreeNode 12 85 12 [1,8,0,0,5,11,7,3,0,2,4] [] [] t129800 = true := by
  dsimp only [t129800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165998_ok,t165999_ok,t166000_ok,t166001_ok]
  decide +kernel
def t129799 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t129799_ok : checkTreeNode 12 85 12 [1,8,0,11,5,0,7,3,0,2,4] [] [] t129799 = true := by
  decide +kernel
def t129798 : CertTree := (.branch false t165994 [(3,t165995),(5,t165996),(8,t165997)])
theorem t129798_ok : checkTreeNode 12 85 12 [1,8,11,0,5,0,7,3,0,2,4] [] [] t129798 = true := by
  dsimp only [t129798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165994_ok,t165995_ok,t165996_ok,t165997_ok]
  decide +kernel
def t129797 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t129797_ok : checkTreeNode 12 85 12 [1,8,0,0,5,0,7,3,0,2,4] [11] [] t129797 = true := by
  decide +kernel
def t129796 : CertTree := (.conflictDup 3 5 8 10)
theorem t129796_ok : checkTreeNode 12 85 12 [1,9,0,8,5,7,0,3,11,2,4] [] [] t129796 = true := by
  decide +kernel
def t129795 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c2c518828c2),(1,p 0x18c6)] [])
theorem t129795_ok : checkTreeNode 12 85 12 [1,9,0,8,5,7,11,3,0,2,4] [] [] t129795 = true := by
  decide +kernel
def t129794 : CertTree := (.conflictDup 1 3 3 6)
theorem t129794_ok : checkTreeNode 12 85 12 [1,9,11,8,5,7,0,3,0,2,4] [] [] t129794 = true := by
  decide +kernel
def t129793 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129793_ok : checkTreeNode 12 85 12 [1,9,0,8,5,7,0,3,0,2,4] [11] [] t129793 = true := by
  decide +kernel
def t129792 : CertTree := (.conflictDup 1 3 8 11)
theorem t129792_ok : checkTreeNode 12 85 12 [1,9,8,0,5,7,0,3,11,2,4] [] [] t129792 = true := by
  decide +kernel
def t129791 : CertTree := (.conflictDup 0 3 5 7)
theorem t129791_ok : checkTreeNode 12 85 12 [1,9,8,0,5,7,11,3,0,2,4] [] [] t129791 = true := by
  decide +kernel
def t129790 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t129790_ok : checkTreeNode 12 85 12 [1,9,8,11,5,7,0,3,0,2,4] [] [] t129790 = true := by
  decide +kernel
def t129789 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129789_ok : checkTreeNode 12 85 12 [1,9,8,0,5,7,0,3,0,2,4] [11] [] t129789 = true := by
  decide +kernel
def t129788 : CertTree := (.conflictDup 5 7 8 11)
theorem t129788_ok : checkTreeNode 12 85 12 [1,8,0,0,5,7,10,3,11,2,4] [] [] t129788 = true := by
  decide +kernel
def t129787 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t129787_ok : checkTreeNode 12 85 12 [1,8,0,11,5,7,10,3,0,2,4] [] [] t129787 = true := by
  decide +kernel
def t129786 : CertTree := (.conflictDup 0 3 5 8)
theorem t129786_ok : checkTreeNode 12 85 12 [1,8,11,0,5,7,10,3,0,2,4] [] [] t129786 = true := by
  decide +kernel
def t129785 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129785_ok : checkTreeNode 12 85 12 [1,8,0,0,5,7,10,3,0,2,4] [11] [] t129785 = true := by
  decide +kernel
def t129784 : CertTree := (.dual 2 [(1,p 0x839c20c6)] [])
theorem t129784_ok : checkTreeNode 12 85 12 [1,8,0,10,5,7,0,3,11,2,4] [] [] t129784 = true := by
  decide +kernel
def t129783 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t129783_ok : checkTreeNode 12 85 12 [1,8,0,10,5,7,11,3,0,2,4] [] [] t129783 = true := by
  decide +kernel
def t129782 : CertTree := (.advance 4 6 t165993)
theorem t129782_ok : checkTreeNode 12 85 12 [1,8,11,10,5,7,0,3,0,2,4] [] [] t129782 = true := by
  dsimp only [t129782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165993_ok]
  decide +kernel
def t129781 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129781_ok : checkTreeNode 12 85 12 [1,8,0,10,5,7,0,3,0,2,4] [11] [] t129781 = true := by
  decide +kernel
def t129780 : CertTree := (.dual 2 [(1,p 0x839c2908)] [])
theorem t129780_ok : checkTreeNode 12 85 12 [1,8,10,0,5,7,0,3,11,2,4] [] [] t129780 = true := by
  decide +kernel
def t129779 : CertTree := (.conflictDup 1 3 5 7)
theorem t129779_ok : checkTreeNode 12 85 12 [1,8,10,0,5,7,11,3,0,2,4] [] [] t129779 = true := by
  decide +kernel
def t129778 : CertTree := (.advance 4 6 t165992)
theorem t129778_ok : checkTreeNode 12 85 12 [1,8,10,11,5,7,0,3,0,2,4] [] [] t129778 = true := by
  dsimp only [t129778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165992_ok]
  decide +kernel
def t129777 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129777_ok : checkTreeNode 12 85 12 [1,8,10,0,5,7,0,3,0,2,4] [11] [] t129777 = true := by
  decide +kernel
def t92596 : CertTree := (.advance 2 4 t130306)
theorem t92596_ok : checkTreeNode 12 85 11 [1,0,7,4,0,6,9,0,8,2,3] [] [] t92596 = true := by
  dsimp only [t92596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130306_ok]
  decide +kernel
def t92595 : CertTree := (.conflictDup 5 7 8 11)
theorem t92595_ok : checkTreeNode 12 85 11 [1,0,7,4,0,6,9,8,10,2,3] [] [] t92595 = true := by
  decide +kernel
def t92594 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t92594_ok : checkTreeNode 12 85 11 [1,0,7,4,10,6,9,8,0,2,3] [] [] t92594 = true := by
  decide +kernel
def t92593 : CertTree := (.conflictDup 1 3 6 8)
theorem t92593_ok : checkTreeNode 12 85 11 [1,10,7,4,0,6,9,8,0,2,3] [] [] t92593 = true := by
  decide +kernel
def t92592 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92592_ok : checkTreeNode 12 85 11 [1,0,7,4,0,6,9,8,0,2,3] [10] [] t92592 = true := by
  decide +kernel
def t92591 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92591_ok : checkTreeNode 12 85 11 [1,0,7,4,0,6,8,9,10,2,3] [] [] t92591 = true := by
  decide +kernel
def t92590 : CertTree := (.conflictDup 3 5 5 7)
theorem t92590_ok : checkTreeNode 12 85 11 [1,0,7,4,10,6,8,9,0,2,3] [] [] t92590 = true := by
  decide +kernel
def t92589 : CertTree := (.conflictDup 1 3 6 8)
theorem t92589_ok : checkTreeNode 12 85 11 [1,10,7,4,0,6,8,9,0,2,3] [] [] t92589 = true := by
  decide +kernel
def t92588 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92588_ok : checkTreeNode 12 85 11 [1,0,7,4,0,6,8,9,0,2,3] [10] [] t92588 = true := by
  decide +kernel
def t92587 : CertTree := (.advance 8 10 t130305)
theorem t92587_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,0,10,9,2,3] [] [] t92587 = true := by
  dsimp only [t92587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130305_ok]
  decide +kernel
def t92586 : CertTree := (.advance 8 10 t130304)
theorem t92586_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,10,0,9,2,3] [] [] t92586 = true := by
  dsimp only [t92586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130304_ok]
  decide +kernel
def t92585 : CertTree := (.conflictDup 3 5 8 11)
theorem t92585_ok : checkTreeNode 12 85 11 [1,7,0,4,10,6,0,0,9,2,3] [] [] t92585 = true := by
  decide +kernel
def t92584 : CertTree := (.conflictDup 2 4 8 11)
theorem t92584_ok : checkTreeNode 12 85 11 [1,7,10,4,0,6,0,0,9,2,3] [] [] t92584 = true := by
  decide +kernel
def t92583 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t92583_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,0,0,9,2,3] [10] [] t92583 = true := by
  decide +kernel
def t92582 : CertTree := (.branch false t130300 [(2,t130301),(4,t130302),(6,t130303)])
theorem t92582_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,0,9,10,2,3] [] [] t92582 = true := by
  dsimp only [t92582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130300_ok,t130301_ok,t130302_ok,t130303_ok]
  decide +kernel
def t92581 : CertTree := (.branch false t130296 [(2,t130297),(4,t130298),(8,t130299)])
theorem t92581_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,10,9,0,2,3] [] [] t92581 = true := by
  dsimp only [t92581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130296_ok,t130297_ok,t130298_ok,t130299_ok]
  decide +kernel
def t92580 : CertTree := (.branch false t130292 [(2,t130293),(6,t130294),(8,t130295)])
theorem t92580_ok : checkTreeNode 12 85 11 [1,7,0,4,10,6,0,9,0,2,3] [] [] t92580 = true := by
  dsimp only [t92580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130292_ok,t130293_ok,t130294_ok,t130295_ok]
  decide +kernel
def t92579 : CertTree := (.branch false t130288 [(4,t130289),(6,t130290),(8,t130291)])
theorem t92579_ok : checkTreeNode 12 85 11 [1,7,10,4,0,6,0,9,0,2,3] [] [] t92579 = true := by
  dsimp only [t92579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130288_ok,t130289_ok,t130290_ok,t130291_ok]
  decide +kernel
def t92578 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t92578_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,0,9,0,2,3] [10] [] t92578 = true := by
  decide +kernel
def t92577 : CertTree := (.conflictDup 5 7 8 11)
theorem t92577_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,9,0,10,2,3] [] [] t92577 = true := by
  decide +kernel
def t92576 : CertTree := (.branch false t130284 [(2,t130285),(4,t130286),(8,t130287)])
theorem t92576_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,9,10,0,2,3] [] [] t92576 = true := by
  dsimp only [t92576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130284_ok,t130285_ok,t130286_ok,t130287_ok]
  decide +kernel
def t92575 : CertTree := (.branch false t130280 [(2,t130281),(7,t130282),(8,t130283)])
theorem t92575_ok : checkTreeNode 12 85 11 [1,7,0,4,10,6,9,0,0,2,3] [] [] t92575 = true := by
  dsimp only [t92575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130280_ok,t130281_ok,t130282_ok,t130283_ok]
  decide +kernel
def t92574 : CertTree := (.branch false t130276 [(4,t130277),(7,t130278),(8,t130279)])
theorem t92574_ok : checkTreeNode 12 85 11 [1,7,10,4,0,6,9,0,0,2,3] [] [] t92574 = true := by
  dsimp only [t92574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130276_ok,t130277_ok,t130278_ok,t130279_ok]
  decide +kernel
def t92573 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t92573_ok : checkTreeNode 12 85 11 [1,7,0,4,0,6,9,0,0,2,3] [10] [] t92573 = true := by
  decide +kernel
def t92572 : CertTree := (.conflictDup 4 6 8 11)
theorem t92572_ok : checkTreeNode 12 85 11 [1,7,0,4,9,6,0,0,10,2,3] [] [] t92572 = true := by
  decide +kernel
def t92571 : CertTree := (.branch false t130272 [(2,t130273),(6,t130274),(8,t130275)])
theorem t92571_ok : checkTreeNode 12 85 11 [1,7,0,4,9,6,0,10,0,2,3] [] [] t92571 = true := by
  dsimp only [t92571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130272_ok,t130273_ok,t130274_ok,t130275_ok]
  decide +kernel
def t92570 : CertTree := (.branch false t130268 [(2,t130269),(7,t130270),(8,t130271)])
theorem t92570_ok : checkTreeNode 12 85 11 [1,7,0,4,9,6,10,0,0,2,3] [] [] t92570 = true := by
  dsimp only [t92570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130268_ok,t130269_ok,t130270_ok,t130271_ok]
  decide +kernel
def t92569 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t92569_ok : checkTreeNode 12 85 11 [1,7,10,4,9,6,0,0,0,2,3] [] [] t92569 = true := by
  decide +kernel
def t92568 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t92568_ok : checkTreeNode 12 85 11 [1,7,0,4,9,6,0,0,0,2,3] [10] [] t92568 = true := by
  decide +kernel
def t92567 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t92567_ok : checkTreeNode 12 85 11 [1,7,9,4,0,6,0,0,10,2,3] [] [] t92567 = true := by
  decide +kernel
def t92566 : CertTree := (.branch false t130264 [(4,t130265),(6,t130266),(8,t130267)])
theorem t92566_ok : checkTreeNode 12 85 11 [1,7,9,4,0,6,0,10,0,2,3] [] [] t92566 = true := by
  dsimp only [t92566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130264_ok,t130265_ok,t130266_ok,t130267_ok]
  decide +kernel
def t92565 : CertTree := (.conflictDup 1 3 5 7)
theorem t92565_ok : checkTreeNode 12 85 11 [1,7,9,4,0,6,10,0,0,2,3] [] [] t92565 = true := by
  decide +kernel
def t92564 : CertTree := (.conflictDup 1 3 4 6)
theorem t92564_ok : checkTreeNode 12 85 11 [1,7,9,4,10,6,0,0,0,2,3] [] [] t92564 = true := by
  decide +kernel
def t92563 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t92563_ok : checkTreeNode 12 85 11 [1,7,9,4,0,6,0,0,0,2,3] [10] [] t92563 = true := by
  decide +kernel
def t92141 : CertTree := (.branch false t129797 [(2,t129798),(3,t129799),(5,t129800),(8,t129801)])
theorem t92141_ok : checkTreeNode 12 85 11 [1,8,0,0,5,0,7,3,0,2,4] [] [] t92141 = true := by
  dsimp only [t92141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129797_ok,t129798_ok,t129799_ok,t129800_ok,t129801_ok]
  decide +kernel
def t92140 : CertTree := (.branch false t129793 [(2,t129794),(6,t129795),(8,t129796)])
theorem t92140_ok : checkTreeNode 12 85 11 [1,9,0,8,5,7,0,3,0,2,4] [] [] t92140 = true := by
  dsimp only [t92140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129793_ok,t129794_ok,t129795_ok,t129796_ok]
  decide +kernel
def t92139 : CertTree := (.branch false t129789 [(3,t129790),(6,t129791),(8,t129792)])
theorem t92139_ok : checkTreeNode 12 85 11 [1,9,8,0,5,7,0,3,0,2,4] [] [] t92139 = true := by
  dsimp only [t92139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129789_ok,t129790_ok,t129791_ok,t129792_ok]
  decide +kernel
def t92138 : CertTree := (.conflictDup 4 6 8 10)
theorem t92138_ok : checkTreeNode 12 85 11 [1,8,0,0,5,7,0,3,10,2,4] [] [] t92138 = true := by
  decide +kernel
def t92137 : CertTree := (.branch false t129785 [(2,t129786),(3,t129787),(8,t129788)])
theorem t92137_ok : checkTreeNode 12 85 11 [1,8,0,0,5,7,10,3,0,2,4] [] [] t92137 = true := by
  dsimp only [t92137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129785_ok,t129786_ok,t129787_ok,t129788_ok]
  decide +kernel
def t92136 : CertTree := (.branch false t129781 [(2,t129782),(6,t129783),(8,t129784)])
theorem t92136_ok : checkTreeNode 12 85 11 [1,8,0,10,5,7,0,3,0,2,4] [] [] t92136 = true := by
  dsimp only [t92136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129781_ok,t129782_ok,t129783_ok,t129784_ok]
  decide +kernel
def t92135 : CertTree := (.branch false t129777 [(3,t129778),(6,t129779),(8,t129780)])
theorem t92135_ok : checkTreeNode 12 85 11 [1,8,10,0,5,7,0,3,0,2,4] [] [] t92135 = true := by
  dsimp only [t92135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129777_ok,t129778_ok,t129779_ok,t129780_ok]
  decide +kernel
def t92134 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t92134_ok : checkTreeNode 12 85 11 [1,8,0,0,5,7,0,3,0,2,4] [10] [] t92134 = true := by
  decide +kernel
def t56086 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t56086_ok : checkTreeNode 12 85 10 [1,0,7,4,0,6,0,9,8,2,3] [] [] t56086 = true := by
  decide +kernel
def t56085 : CertTree := (.advance 8 10 t92596)
theorem t56085_ok : checkTreeNode 12 85 10 [1,0,7,4,0,6,9,0,8,2,3] [] [] t56085 = true := by
  dsimp only [t56085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92596_ok]
  decide +kernel
def t56084 : CertTree := (.conflictDup 3 5 8 11)
theorem t56084_ok : checkTreeNode 12 85 10 [1,0,7,4,9,6,0,0,8,2,3] [] [] t56084 = true := by
  decide +kernel
def t56083 : CertTree := (.conflictDup 0 2 8 10)
theorem t56083_ok : checkTreeNode 12 85 10 [1,9,7,4,0,6,0,0,8,2,3] [] [] t56083 = true := by
  decide +kernel
def t56082 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t56082_ok : checkTreeNode 12 85 10 [1,0,7,4,0,6,0,0,8,2,3] [9] [] t56082 = true := by
  decide +kernel
def t56081 : CertTree := (.conflictDup 2 4 8 10)
theorem t56081_ok : checkTreeNode 12 85 10 [1,0,7,4,0,6,0,8,9,2,3] [] [] t56081 = true := by
  decide +kernel
def t56080 : CertTree := (.branch false t92592 [(1,t92593),(4,t92594),(8,t92595)])
theorem t56080_ok : checkTreeNode 12 85 10 [1,0,7,4,0,6,9,8,0,2,3] [] [] t56080 = true := by
  dsimp only [t56080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92592_ok,t92593_ok,t92594_ok,t92595_ok]
  decide +kernel
def t56079 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56079_ok : checkTreeNode 12 85 10 [1,0,7,4,9,6,0,8,0,2,3] [] [] t56079 = true := by
  decide +kernel
def t56078 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946),(1,p 0x39ce)] [])
theorem t56078_ok : checkTreeNode 12 85 10 [1,9,7,4,0,6,0,8,0,2,3] [] [] t56078 = true := by
  decide +kernel
def t56077 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t56077_ok : checkTreeNode 12 85 10 [1,0,7,4,0,6,0,8,0,2,3] [9] [] t56077 = true := by
  decide +kernel
def t56076 : CertTree := (.conflictDup 5 7 8 11)
theorem t56076_ok : checkTreeNode 12 85 10 [1,0,7,4,0,6,8,0,9,2,3] [] [] t56076 = true := by
  decide +kernel
def t56075 : CertTree := (.branch false t92588 [(1,t92589),(4,t92590),(8,t92591)])
theorem t56075_ok : checkTreeNode 12 85 10 [1,0,7,4,0,6,8,9,0,2,3] [] [] t56075 = true := by
  dsimp only [t56075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92588_ok,t92589_ok,t92590_ok,t92591_ok]
  decide +kernel
def t56074 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56074_ok : checkTreeNode 12 85 10 [1,0,7,4,9,6,8,0,0,2,3] [] [] t56074 = true := by
  decide +kernel
def t56073 : CertTree := (.dual 10000 [(3333,p 0x5d121071a2948),(3334,p 0x4210)] [])
theorem t56073_ok : checkTreeNode 12 85 10 [1,9,7,4,0,6,8,0,0,2,3] [] [] t56073 = true := by
  decide +kernel
def t56072 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t56072_ok : checkTreeNode 12 85 10 [1,0,7,4,0,6,8,0,0,2,3] [9] [] t56072 = true := by
  decide +kernel
def t56071 : CertTree := (.branch false t92583 [(2,t92584),(4,t92585),(6,t92586),(7,t92587)])
theorem t56071_ok : checkTreeNode 12 85 10 [1,7,0,4,0,6,0,0,9,2,3] [] [] t56071 = true := by
  dsimp only [t56071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92583_ok,t92584_ok,t92585_ok,t92586_ok,t92587_ok]
  decide +kernel
def t56070 : CertTree := (.branch false t92578 [(2,t92579),(4,t92580),(6,t92581),(8,t92582)])
theorem t56070_ok : checkTreeNode 12 85 10 [1,7,0,4,0,6,0,9,0,2,3] [] [] t56070 = true := by
  dsimp only [t56070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92578_ok,t92579_ok,t92580_ok,t92581_ok,t92582_ok]
  decide +kernel
def t56069 : CertTree := (.branch false t92573 [(2,t92574),(4,t92575),(7,t92576),(8,t92577)])
theorem t56069_ok : checkTreeNode 12 85 10 [1,7,0,4,0,6,9,0,0,2,3] [] [] t56069 = true := by
  dsimp only [t56069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92573_ok,t92574_ok,t92575_ok,t92576_ok,t92577_ok]
  decide +kernel
def t56068 : CertTree := (.branch false t92568 [(2,t92569),(6,t92570),(7,t92571),(8,t92572)])
theorem t56068_ok : checkTreeNode 12 85 10 [1,7,0,4,9,6,0,0,0,2,3] [] [] t56068 = true := by
  dsimp only [t56068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92568_ok,t92569_ok,t92570_ok,t92571_ok,t92572_ok]
  decide +kernel
def t56067 : CertTree := (.branch false t92563 [(4,t92564),(6,t92565),(7,t92566),(8,t92567)])
theorem t56067_ok : checkTreeNode 12 85 10 [1,7,9,4,0,6,0,0,0,2,3] [] [] t56067 = true := by
  dsimp only [t56067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92563_ok,t92564_ok,t92565_ok,t92566_ok,t92567_ok]
  decide +kernel
def t56066 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t56066_ok : checkTreeNode 12 85 10 [1,7,0,4,0,6,0,0,0,2,3] [9] [] t56066 = true := by
  decide +kernel
def t55654 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55654_ok : checkTreeNode 12 85 10 [1,0,8,0,5,0,7,3,9,2,4] [] [] t55654 = true := by
  decide +kernel
def t55653 : CertTree := (.dual 9998 [(714,p 0x5cb4a05a4e2d261492911c83162882),(715,p 0x10840a1082),(1428,p 0xa1082)] [])
theorem t55653_ok : checkTreeNode 12 85 10 [1,0,8,0,5,9,7,3,0,2,4] [] [] t55653 = true := by
  decide +kernel
def t55652 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55652_ok : checkTreeNode 12 85 10 [1,0,8,9,5,0,7,3,0,2,4] [] [] t55652 = true := by
  decide +kernel
def t55651 : CertTree := (.conflictDup 0 2 6 8)
theorem t55651_ok : checkTreeNode 12 85 10 [1,9,8,0,5,0,7,3,0,2,4] [] [] t55651 = true := by
  decide +kernel
def t55650 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55650_ok : checkTreeNode 12 85 10 [1,0,8,0,5,0,7,3,0,2,4] [9] [] t55650 = true := by
  decide +kernel
def t55649 : CertTree := (.advance 6 8 t92141)
theorem t55649_ok : checkTreeNode 12 85 10 [1,8,0,0,5,0,7,3,0,2,4] [] [] t55649 = true := by
  dsimp only [t55649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92141_ok]
  decide +kernel
def t55648 : CertTree := (.conflictDup 4 6 7 9)
theorem t55648_ok : checkTreeNode 12 85 10 [1,0,0,8,5,7,0,3,9,2,4] [] [] t55648 = true := by
  decide +kernel
def t55647 : CertTree := (.conflictDup 4 6 6 8)
theorem t55647_ok : checkTreeNode 12 85 10 [1,0,0,8,5,7,9,3,0,2,4] [] [] t55647 = true := by
  decide +kernel
def t55646 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55646_ok : checkTreeNode 12 85 10 [1,0,9,8,5,7,0,3,0,2,4] [] [] t55646 = true := by
  decide +kernel
def t55645 : CertTree := (.advance 0 2 t92140)
theorem t55645_ok : checkTreeNode 12 85 10 [1,9,0,8,5,7,0,3,0,2,4] [] [] t55645 = true := by
  dsimp only [t55645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92140_ok]
  decide +kernel
def t55644 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t55644_ok : checkTreeNode 12 85 10 [1,0,0,8,5,7,0,3,0,2,4] [9] [] t55644 = true := by
  decide +kernel
def t55643 : CertTree := (.conflictDup 4 6 7 9)
theorem t55643_ok : checkTreeNode 12 85 10 [1,0,8,0,5,7,0,3,9,2,4] [] [] t55643 = true := by
  decide +kernel
def t55642 : CertTree := (.conflictDup 4 6 6 8)
theorem t55642_ok : checkTreeNode 12 85 10 [1,0,8,0,5,7,9,3,0,2,4] [] [] t55642 = true := by
  decide +kernel
def t55641 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55641_ok : checkTreeNode 12 85 10 [1,0,8,9,5,7,0,3,0,2,4] [] [] t55641 = true := by
  decide +kernel
def t55640 : CertTree := (.advance 0 2 t92139)
theorem t55640_ok : checkTreeNode 12 85 10 [1,9,8,0,5,7,0,3,0,2,4] [] [] t55640 = true := by
  dsimp only [t55640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92139_ok]
  decide +kernel
def t55639 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55639_ok : checkTreeNode 12 85 10 [1,0,8,0,5,7,0,3,0,2,4] [9] [] t55639 = true := by
  decide +kernel
def t55638 : CertTree := (.branch false t92134 [(2,t92135),(3,t92136),(6,t92137),(8,t92138)])
theorem t55638_ok : checkTreeNode 12 85 10 [1,8,0,0,5,7,0,3,0,2,4] [] [] t55638 = true := by
  dsimp only [t55638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92134_ok,t92135_ok,t92136_ok,t92137_ok,t92138_ok]
  decide +kernel
def t30010 : CertTree := (.branch false t56082 [(1,t56083),(4,t56084),(6,t56085),(7,t56086)])
theorem t30010_ok : checkTreeNode 12 85 9 [1,0,7,4,0,6,0,0,8,2,3] [] [] t30010 = true := by
  dsimp only [t30010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56082_ok,t56083_ok,t56084_ok,t56085_ok,t56086_ok]
  decide +kernel
def t30009 : CertTree := (.branch false t56077 [(1,t56078),(4,t56079),(6,t56080),(8,t56081)])
theorem t30009_ok : checkTreeNode 12 85 9 [1,0,7,4,0,6,0,8,0,2,3] [] [] t30009 = true := by
  dsimp only [t30009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56077_ok,t56078_ok,t56079_ok,t56080_ok,t56081_ok]
  decide +kernel
def t30008 : CertTree := (.branch false t56072 [(1,t56073),(4,t56074),(7,t56075),(8,t56076)])
theorem t30008_ok : checkTreeNode 12 85 9 [1,0,7,4,0,6,8,0,0,2,3] [] [] t30008 = true := by
  dsimp only [t30008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56072_ok,t56073_ok,t56074_ok,t56075_ok,t56076_ok]
  decide +kernel
def t30007 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t30007_ok : checkTreeNode 12 85 9 [1,0,7,4,8,6,0,0,0,2,3] [] [] t30007 = true := by
  decide +kernel
def t30006 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t30006_ok : checkTreeNode 12 85 9 [1,8,7,4,0,6,0,0,0,2,3] [] [] t30006 = true := by
  decide +kernel
def t30005 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t30005_ok : checkTreeNode 12 85 9 [1,0,7,4,0,6,0,0,0,2,3] [8] [] t30005 = true := by
  decide +kernel
def t30004 : CertTree := (.branch false t56066 [(2,t56067),(4,t56068),(6,t56069),(7,t56070),(8,t56071)])
theorem t30004_ok : checkTreeNode 12 85 9 [1,7,0,4,0,6,0,0,0,2,3] [] [] t30004 = true := by
  dsimp only [t30004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56066_ok,t56067_ok,t56068_ok,t56069_ok,t56070_ok,t56071_ok]
  decide +kernel
def t29807 : CertTree := (.conflictDup 6 8 8 10)
theorem t29807_ok : checkTreeNode 12 85 9 [1,0,0,0,5,0,7,3,8,2,4] [] [] t29807 = true := by
  decide +kernel
def t29806 : CertTree := (.dual 10005 [(267,p 0xb96940b49c5a4c2d25226962882),(600,p 0x5cb4a05a4e25261e6962882),(200,p 0x1238a1082),(1133,p 0x38a1082),(200,p 0xa1082)] [])
theorem t29806_ok : checkTreeNode 12 85 9 [1,0,0,0,5,8,7,3,0,2,4] [] [] t29806 = true := by
  decide +kernel
def t29805 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t29805_ok : checkTreeNode 12 85 9 [1,0,0,8,5,0,7,3,0,2,4] [] [] t29805 = true := by
  decide +kernel
def t29804 : CertTree := (.branch false t55650 [(1,t55651),(3,t55652),(5,t55653),(8,t55654)])
theorem t29804_ok : checkTreeNode 12 85 9 [1,0,8,0,5,0,7,3,0,2,4] [] [] t29804 = true := by
  dsimp only [t29804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55650_ok,t55651_ok,t55652_ok,t55653_ok,t55654_ok]
  decide +kernel
def t29803 : CertTree := (.advance 0 2 t55649)
theorem t29803_ok : checkTreeNode 12 85 9 [1,8,0,0,5,0,7,3,0,2,4] [] [] t29803 = true := by
  dsimp only [t29803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55649_ok]
  decide +kernel
def t29802 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t29802_ok : checkTreeNode 12 85 9 [1,0,0,0,5,0,7,3,0,2,4] [8] [] t29802 = true := by
  decide +kernel
def t29801 : CertTree := (.dual 48 [(2,p 0x2e49cc20e51e6962882),(1,p 0x2641cc1ce51a5922082),(2,p 0x2241cc1ce51a4922082),(3,p 0x111ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t29801_ok : checkTreeNode 12 85 9 [1,0,0,0,5,7,0,3,8,2,4] [] [] t29801 = true := by
  decide +kernel
def t29800 : CertTree := (.dual 10005 [(267,p 0xb96940b49c5a4c2d25226962882),(600,p 0x5cb4a05a4e25261e6962882),(200,p 0x1238a1082),(1133,p 0x38a1082),(200,p 0xa1082)] [])
theorem t29800_ok : checkTreeNode 12 85 9 [1,0,0,0,5,7,8,3,0,2,4] [] [] t29800 = true := by
  decide +kernel
def t29799 : CertTree := (.branch false t55644 [(1,t55645),(2,t55646),(6,t55647),(8,t55648)])
theorem t29799_ok : checkTreeNode 12 85 9 [1,0,0,8,5,7,0,3,0,2,4] [] [] t29799 = true := by
  dsimp only [t29799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55644_ok,t55645_ok,t55646_ok,t55647_ok,t55648_ok]
  decide +kernel
def t29798 : CertTree := (.branch false t55639 [(1,t55640),(3,t55641),(6,t55642),(8,t55643)])
theorem t29798_ok : checkTreeNode 12 85 9 [1,0,8,0,5,7,0,3,0,2,4] [] [] t29798 = true := by
  dsimp only [t29798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55639_ok,t55640_ok,t55641_ok,t55642_ok,t55643_ok]
  decide +kernel
def t29797 : CertTree := (.advance 0 2 t55638)
theorem t29797_ok : checkTreeNode 12 85 9 [1,8,0,0,5,7,0,3,0,2,4] [] [] t29797 = true := by
  dsimp only [t29797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55638_ok]
  decide +kernel
def t29796 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t29796_ok : checkTreeNode 12 85 9 [1,0,0,0,5,7,0,3,0,2,4] [8] [] t29796 = true := by
  decide +kernel
def t15223 : CertTree := (.branch false t30005 [(1,t30006),(4,t30007),(6,t30008),(7,t30009),(8,t30010)])
theorem t15223_ok : checkTreeNode 12 85 8 [1,0,7,4,0,6,0,0,0,2,3] [] [] t15223 = true := by
  dsimp only [t15223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30005_ok,t30006_ok,t30007_ok,t30008_ok,t30009_ok,t30010_ok]
  decide +kernel
def t15222 : CertTree := (.advance 0 2 t30004)
theorem t15222_ok : checkTreeNode 12 85 8 [1,7,0,4,0,6,0,0,0,2,3] [] [] t15222 = true := by
  dsimp only [t15222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30004_ok]
  decide +kernel
def t15221 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t15221_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,0,0,0,2,3] [7] [] t15221 = true := by
  decide +kernel
def t15156 : CertTree := (.dual 48 [(2,p 0x5d320c51e6962882),(1,p 0x4d11cc51a5922082),(2,p 0x4511cc51a4922082),(3,p 0x44f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t15156_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,0,3,7,2,4] [] [] t15156 = true := by
  decide +kernel
def t15155 : CertTree := (.branch false t29802 [(1,t29803),(2,t29804),(3,t29805),(5,t29806),(8,t29807)])
theorem t15155_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,7,3,0,2,4] [] [] t15155 = true := by
  dsimp only [t15155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29802_ok,t29803_ok,t29804_ok,t29805_ok,t29806_ok,t29807_ok]
  decide +kernel
def t15154 : CertTree := (.branch false t29796 [(1,t29797),(2,t29798),(3,t29799),(6,t29800),(8,t29801)])
theorem t15154_ok : checkTreeNode 12 85 8 [1,0,0,0,5,7,0,3,0,2,4] [] [] t15154 = true := by
  dsimp only [t15154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29796_ok,t29797_ok,t29798_ok,t29799_ok,t29800_ok,t29801_ok]
  decide +kernel
end Pure12L85
