import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t193972 : CertTree := (.conflictDup 1 4 8 11)
theorem t193972_ok : checkTreeNode 12 85 14 [1,11,7,3,0,4,5,0,13,6,2] [] [] t193972 = true := by
  decide +kernel
def t193971 : CertTree := (.conflictDup 1 3 6 8)
theorem t193971_ok : checkTreeNode 12 85 14 [1,11,7,3,0,4,5,13,0,6,2] [] [] t193971 = true := by
  decide +kernel
def t193970 : CertTree := (.conflictDup 0 4 4 7)
theorem t193970_ok : checkTreeNode 12 85 14 [1,11,7,3,13,4,5,0,0,6,2] [] [] t193970 = true := by
  decide +kernel
def t193969 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t193969_ok : checkTreeNode 12 85 14 [1,11,7,3,0,4,5,0,0,6,2] [13] [] t193969 = true := by
  decide +kernel
def t193968 : CertTree := (.conflictDup 1 4 8 10)
theorem t193968_ok : checkTreeNode 12 85 14 [1,6,12,3,0,4,5,11,13,8,2] [] [] t193968 = true := by
  decide +kernel
def t193967 : CertTree := (.conflictDup 3 5 6 8)
theorem t193967_ok : checkTreeNode 12 85 14 [1,6,12,3,13,4,5,11,0,8,2] [] [] t193967 = true := by
  decide +kernel
def t193966 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t193966_ok : checkTreeNode 12 85 14 [1,6,12,3,0,4,5,11,0,8,2] [13] [] t193966 = true := by
  decide +kernel
def t172180 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t172180_ok : checkTreeNode 12 85 13 [1,10,0,3,0,4,5,12,7,6,2] [] [] t172180 = true := by
  decide +kernel
def t172179 : CertTree := (.conflictDup 3 5 8 11)
theorem t172179_ok : checkTreeNode 12 85 13 [1,10,0,3,12,4,5,0,7,6,2] [] [] t172179 = true := by
  decide +kernel
def t172178 : CertTree := (.conflictDup 2 4 8 11)
theorem t172178_ok : checkTreeNode 12 85 13 [1,10,12,3,0,4,5,0,7,6,2] [] [] t172178 = true := by
  decide +kernel
def t172177 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t172177_ok : checkTreeNode 12 85 13 [1,10,0,3,0,4,5,0,7,6,2] [12] [] t172177 = true := by
  decide +kernel
def t172176 : CertTree := (.conflictDup 6 8 8 10)
theorem t172176_ok : checkTreeNode 12 85 13 [1,0,7,3,0,4,5,12,11,6,2] [] [] t172176 = true := by
  decide +kernel
def t172175 : CertTree := (.conflictDup 3 6 8 11)
theorem t172175_ok : checkTreeNode 12 85 13 [1,0,7,3,12,4,5,0,11,6,2] [] [] t172175 = true := by
  decide +kernel
def t172174 : CertTree := (.conflictDup 1 3 8 11)
theorem t172174_ok : checkTreeNode 12 85 13 [1,12,7,3,0,4,5,0,11,6,2] [] [] t172174 = true := by
  decide +kernel
def t172173 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t172173_ok : checkTreeNode 12 85 13 [1,0,7,3,0,4,5,0,11,6,2] [12] [] t172173 = true := by
  decide +kernel
def t172172 : CertTree := (.branch false t193969 [(4,t193970),(7,t193971),(8,t193972)])
theorem t172172_ok : checkTreeNode 12 85 13 [1,11,7,3,0,4,5,0,0,6,2] [] [] t172172 = true := by
  dsimp only [t172172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193969_ok,t193970_ok,t193971_ok,t193972_ok]
  decide +kernel
def t172171 : CertTree := (.conflictDup 5 8 8 11)
theorem t172171_ok : checkTreeNode 12 85 13 [1,6,0,3,0,4,5,12,11,8,2] [] [] t172171 = true := by
  decide +kernel
def t172170 : CertTree := (.conflictDup 4 7 8 11)
theorem t172170_ok : checkTreeNode 12 85 13 [1,6,0,3,12,4,5,0,11,8,2] [] [] t172170 = true := by
  decide +kernel
def t172169 : CertTree := (.conflictDup 1 4 8 11)
theorem t172169_ok : checkTreeNode 12 85 13 [1,6,12,3,0,4,5,0,11,8,2] [] [] t172169 = true := by
  decide +kernel
def t172168 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t172168_ok : checkTreeNode 12 85 13 [1,6,0,3,0,4,5,0,11,8,2] [12] [] t172168 = true := by
  decide +kernel
def t172167 : CertTree := (.conflictDup 5 8 8 10)
theorem t172167_ok : checkTreeNode 12 85 13 [1,6,0,3,0,4,5,11,12,8,2] [] [] t172167 = true := by
  decide +kernel
def t172166 : CertTree := (.conflictDup 4 6 6 8)
theorem t172166_ok : checkTreeNode 12 85 13 [1,6,0,3,12,4,5,11,0,8,2] [] [] t172166 = true := by
  decide +kernel
def t172165 : CertTree := (.branch false t193966 [(4,t193967),(8,t193968)])
theorem t172165_ok : checkTreeNode 12 85 13 [1,6,12,3,0,4,5,11,0,8,2] [] [] t172165 = true := by
  dsimp only [t172165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193966_ok,t193967_ok,t193968_ok]
  decide +kernel
def t172164 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t172164_ok : checkTreeNode 12 85 13 [1,6,0,3,0,4,5,11,0,8,2] [12] [] t172164 = true := by
  decide +kernel
def t172163 : CertTree := (.conflictDup 1 4 8 10)
theorem t172163_ok : checkTreeNode 12 85 13 [1,6,11,3,0,4,5,0,12,8,2] [] [] t172163 = true := by
  decide +kernel
def t172162 : CertTree := (.conflictDup 1 3 6 8)
theorem t172162_ok : checkTreeNode 12 85 13 [1,6,11,3,0,4,5,12,0,8,2] [] [] t172162 = true := by
  decide +kernel
def t172161 : CertTree := (.conflictDup 0 4 4 7)
theorem t172161_ok : checkTreeNode 12 85 13 [1,6,11,3,12,4,5,0,0,8,2] [] [] t172161 = true := by
  decide +kernel
def t172160 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t172160_ok : checkTreeNode 12 85 13 [1,6,11,3,0,4,5,0,0,8,2] [12] [] t172160 = true := by
  decide +kernel
def t137584 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t137584_ok : checkTreeNode 12 85 12 [1,0,7,3,0,4,9,5,11,6,2] [] [] t137584 = true := by
  decide +kernel
def t137583 : CertTree := (.conflictDup 3 5 6 8)
theorem t137583_ok : checkTreeNode 12 85 12 [1,0,7,3,11,4,9,5,0,6,2] [] [] t137583 = true := by
  decide +kernel
def t137582 : CertTree := (.conflictDup 1 3 5 8)
theorem t137582_ok : checkTreeNode 12 85 12 [1,11,7,3,0,4,9,5,0,6,2] [] [] t137582 = true := by
  decide +kernel
def t137581 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t137581_ok : checkTreeNode 12 85 12 [1,0,7,3,0,4,9,5,0,6,2] [11] [] t137581 = true := by
  decide +kernel
def t137580 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137580_ok : checkTreeNode 12 85 12 [1,6,0,3,0,4,11,5,9,8,2] [] [] t137580 = true := by
  decide +kernel
def t137579 : CertTree := (.conflictDup 3 5 7 9)
theorem t137579_ok : checkTreeNode 12 85 12 [1,6,0,3,11,4,0,5,9,8,2] [] [] t137579 = true := by
  decide +kernel
def t137578 : CertTree := (.conflictDup 1 3 8 10)
theorem t137578_ok : checkTreeNode 12 85 12 [1,6,11,3,0,4,0,5,9,8,2] [] [] t137578 = true := by
  decide +kernel
def t137577 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137577_ok : checkTreeNode 12 85 12 [1,6,0,3,0,4,0,5,9,8,2] [11] [] t137577 = true := by
  decide +kernel
def t137576 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137576_ok : checkTreeNode 12 85 12 [1,6,0,3,0,4,9,5,11,8,2] [] [] t137576 = true := by
  decide +kernel
def t137575 : CertTree := (.conflictDup 3 5 6 8)
theorem t137575_ok : checkTreeNode 12 85 12 [1,6,0,3,11,4,9,5,0,8,2] [] [] t137575 = true := by
  decide +kernel
def t137574 : CertTree := (.conflictDup 2 4 6 8)
theorem t137574_ok : checkTreeNode 12 85 12 [1,6,11,3,0,4,9,5,0,8,2] [] [] t137574 = true := by
  decide +kernel
def t137573 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137573_ok : checkTreeNode 12 85 12 [1,6,0,3,0,4,9,5,0,8,2] [11] [] t137573 = true := by
  decide +kernel
def t137572 : CertTree := (.conflictDup 3 6 7 9)
theorem t137572_ok : checkTreeNode 12 85 12 [1,6,0,3,9,4,0,5,11,8,2] [] [] t137572 = true := by
  decide +kernel
def t137571 : CertTree := (.conflictDup 3 6 6 8)
theorem t137571_ok : checkTreeNode 12 85 12 [1,6,0,3,9,4,11,5,0,8,2] [] [] t137571 = true := by
  decide +kernel
def t137570 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t137570_ok : checkTreeNode 12 85 12 [1,6,11,3,9,4,0,5,0,8,2] [] [] t137570 = true := by
  decide +kernel
def t137569 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137569_ok : checkTreeNode 12 85 12 [1,6,0,3,9,4,0,5,0,8,2] [11] [] t137569 = true := by
  decide +kernel
def t137568 : CertTree := (.branch false t172177 [(2,t172178),(4,t172179),(7,t172180)])
theorem t137568_ok : checkTreeNode 12 85 12 [1,10,0,3,0,4,5,0,7,6,2] [] [] t137568 = true := by
  dsimp only [t137568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172177_ok,t172178_ok,t172179_ok,t172180_ok]
  decide +kernel
def t137567 : CertTree := (.branch false t172173 [(1,t172174),(4,t172175),(7,t172176)])
theorem t137567_ok : checkTreeNode 12 85 12 [1,0,7,3,0,4,5,0,11,6,2] [] [] t137567 = true := by
  dsimp only [t137567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172173_ok,t172174_ok,t172175_ok,t172176_ok]
  decide +kernel
def t137566 : CertTree := (.dual 9998 [(588,p 0x5cb4a05a4e2d262241481ca31a3082),(147,p 0x5cb4a0524e25261e394818a3122082),(1618,p 0x25290a1082)] [])
theorem t137566_ok : checkTreeNode 12 85 12 [1,0,7,3,0,4,5,11,0,6,2] [] [] t137566 = true := by
  decide +kernel
def t137565 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t137565_ok : checkTreeNode 12 85 12 [1,0,7,3,11,4,5,0,0,6,2] [] [] t137565 = true := by
  decide +kernel
def t137564 : CertTree := (.advance 0 2 t172172)
theorem t137564_ok : checkTreeNode 12 85 12 [1,11,7,3,0,4,5,0,0,6,2] [] [] t137564 = true := by
  dsimp only [t137564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172172_ok]
  decide +kernel
def t137563 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t137563_ok : checkTreeNode 12 85 12 [1,0,7,3,0,4,5,0,0,6,2] [11] [] t137563 = true := by
  decide +kernel
def t137562 : CertTree := (.conflictDup 6 8 8 10)
theorem t137562_ok : checkTreeNode 12 85 12 [1,7,0,3,0,4,5,11,6,10,2] [] [] t137562 = true := by
  decide +kernel
def t137561 : CertTree := (.conflictDup 3 6 8 11)
theorem t137561_ok : checkTreeNode 12 85 12 [1,7,0,3,11,4,5,0,6,10,2] [] [] t137561 = true := by
  decide +kernel
def t137560 : CertTree := (.conflictDup 1 3 8 11)
theorem t137560_ok : checkTreeNode 12 85 12 [1,7,11,3,0,4,5,0,6,10,2] [] [] t137560 = true := by
  decide +kernel
def t137559 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137559_ok : checkTreeNode 12 85 12 [1,7,0,3,0,4,5,0,6,10,2] [11] [] t137559 = true := by
  decide +kernel
def t137558 : CertTree := (.branch false t172168 [(2,t172169),(4,t172170),(7,t172171)])
theorem t137558_ok : checkTreeNode 12 85 12 [1,6,0,3,0,4,5,0,11,8,2] [] [] t137558 = true := by
  dsimp only [t137558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172168_ok,t172169_ok,t172170_ok,t172171_ok]
  decide +kernel
def t137557 : CertTree := (.branch false t172164 [(2,t172165),(4,t172166),(8,t172167)])
theorem t137557_ok : checkTreeNode 12 85 12 [1,6,0,3,0,4,5,11,0,8,2] [] [] t137557 = true := by
  dsimp only [t137557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172164_ok,t172165_ok,t172166_ok,t172167_ok]
  decide +kernel
def t137556 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2)] [])
theorem t137556_ok : checkTreeNode 12 85 12 [1,6,0,3,11,4,5,0,0,8,2] [] [] t137556 = true := by
  decide +kernel
def t137555 : CertTree := (.branch false t172160 [(4,t172161),(7,t172162),(8,t172163)])
theorem t137555_ok : checkTreeNode 12 85 12 [1,6,11,3,0,4,5,0,0,8,2] [] [] t137555 = true := by
  dsimp only [t137555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172160_ok,t172161_ok,t172162_ok,t172163_ok]
  decide +kernel
def t137554 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137554_ok : checkTreeNode 12 85 12 [1,6,0,3,0,4,5,0,0,8,2] [11] [] t137554 = true := by
  decide +kernel
def t137553 : CertTree := (.conflictDup 5 8 8 11)
theorem t137553_ok : checkTreeNode 12 85 12 [1,6,0,3,0,4,5,11,8,10,2] [] [] t137553 = true := by
  decide +kernel
def t137552 : CertTree := (.conflictDup 4 7 8 11)
theorem t137552_ok : checkTreeNode 12 85 12 [1,6,0,3,11,4,5,0,8,10,2] [] [] t137552 = true := by
  decide +kernel
def t137551 : CertTree := (.conflictDup 1 4 8 11)
theorem t137551_ok : checkTreeNode 12 85 12 [1,6,11,3,0,4,5,0,8,10,2] [] [] t137551 = true := by
  decide +kernel
def t137550 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137550_ok : checkTreeNode 12 85 12 [1,6,0,3,0,4,5,0,8,10,2] [11] [] t137550 = true := by
  decide +kernel
def t137549 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137549_ok : checkTreeNode 12 85 12 [1,6,0,3,0,4,5,8,11,10,2] [] [] t137549 = true := by
  decide +kernel
def t137548 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c3c518828c2)] [])
theorem t137548_ok : checkTreeNode 12 85 12 [1,6,0,3,11,4,5,8,0,10,2] [] [] t137548 = true := by
  decide +kernel
def t137547 : CertTree := (.conflictDup 1 3 5 8)
theorem t137547_ok : checkTreeNode 12 85 12 [1,6,11,3,0,4,5,8,0,10,2] [] [] t137547 = true := by
  decide +kernel
def t137546 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137546_ok : checkTreeNode 12 85 12 [1,6,0,3,0,4,5,8,0,10,2] [11] [] t137546 = true := by
  decide +kernel
def t99048 : CertTree := (.branch false t137581 [(1,t137582),(4,t137583),(8,t137584)])
theorem t99048_ok : checkTreeNode 12 85 11 [1,0,7,3,0,4,9,5,0,6,2] [] [] t99048 = true := by
  dsimp only [t99048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137581_ok,t137582_ok,t137583_ok,t137584_ok]
  decide +kernel
def t99047 : CertTree := (.branch false t137577 [(2,t137578),(4,t137579),(6,t137580)])
theorem t99047_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,0,5,9,8,2] [] [] t99047 = true := by
  dsimp only [t99047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137577_ok,t137578_ok,t137579_ok,t137580_ok]
  decide +kernel
def t99046 : CertTree := (.branch false t137573 [(2,t137574),(4,t137575),(8,t137576)])
theorem t99046_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,9,5,0,8,2] [] [] t99046 = true := by
  dsimp only [t99046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137573_ok,t137574_ok,t137575_ok,t137576_ok]
  decide +kernel
def t99045 : CertTree := (.branch false t137569 [(2,t137570),(6,t137571),(8,t137572)])
theorem t99045_ok : checkTreeNode 12 85 11 [1,6,0,3,9,4,0,5,0,8,2] [] [] t99045 = true := by
  dsimp only [t99045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137569_ok,t137570_ok,t137571_ok,t137572_ok]
  decide +kernel
def t99044 : CertTree := (.conflictDup 5 8 8 11)
theorem t99044_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,10,5,8,9,2] [] [] t99044 = true := by
  decide +kernel
def t99043 : CertTree := (.conflictDup 3 6 8 10)
theorem t99043_ok : checkTreeNode 12 85 11 [1,6,0,3,10,4,0,5,8,9,2] [] [] t99043 = true := by
  decide +kernel
def t99042 : CertTree := (.conflictDup 1 4 8 11)
theorem t99042_ok : checkTreeNode 12 85 11 [1,6,10,3,0,4,0,5,8,9,2] [] [] t99042 = true := by
  decide +kernel
def t99041 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99041_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,0,5,8,9,2] [10] [] t99041 = true := by
  decide +kernel
def t99040 : CertTree := (.dual 10002 [(153,p 0x2649483c618830c2),(229,p 0x2241482c418820c2),(1068,p 0x1e314824418820c2)] [])
theorem t99040_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,8,5,10,9,2] [] [] t99040 = true := by
  decide +kernel
def t99039 : CertTree := (.conflictDup 3 5 6 8)
theorem t99039_ok : checkTreeNode 12 85 11 [1,6,0,3,10,4,8,5,0,9,2] [] [] t99039 = true := by
  decide +kernel
def t99038 : CertTree := (.conflictDup 2 4 6 8)
theorem t99038_ok : checkTreeNode 12 85 11 [1,6,10,3,0,4,8,5,0,9,2] [] [] t99038 = true := by
  decide +kernel
def t99037 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t99037_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,8,5,0,9,2] [10] [] t99037 = true := by
  decide +kernel
def t99036 : CertTree := (.conflictDup 6 8 8 11)
theorem t99036_ok : checkTreeNode 12 85 11 [1,0,0,3,0,4,5,10,7,6,2] [] [] t99036 = true := by
  decide +kernel
def t99035 : CertTree := (.conflictDup 3 5 8 10)
theorem t99035_ok : checkTreeNode 12 85 11 [1,0,0,3,10,4,5,0,7,6,2] [] [] t99035 = true := by
  decide +kernel
def t99034 : CertTree := (.conflictDup 2 4 8 10)
theorem t99034_ok : checkTreeNode 12 85 11 [1,0,10,3,0,4,5,0,7,6,2] [] [] t99034 = true := by
  decide +kernel
def t99033 : CertTree := (.advance 0 2 t137568)
theorem t99033_ok : checkTreeNode 12 85 11 [1,10,0,3,0,4,5,0,7,6,2] [] [] t99033 = true := by
  dsimp only [t99033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137568_ok]
  decide +kernel
def t99032 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t99032_ok : checkTreeNode 12 85 11 [1,0,0,3,0,4,5,0,7,6,2] [10] [] t99032 = true := by
  decide +kernel
def t99031 : CertTree := (.branch false t137563 [(1,t137564),(4,t137565),(7,t137566),(8,t137567)])
theorem t99031_ok : checkTreeNode 12 85 11 [1,0,7,3,0,4,5,0,0,6,2] [] [] t99031 = true := by
  dsimp only [t99031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137563_ok,t137564_ok,t137565_ok,t137566_ok,t137567_ok]
  decide +kernel
def t99030 : CertTree := (.branch false t137559 [(2,t137560),(4,t137561),(7,t137562)])
theorem t99030_ok : checkTreeNode 12 85 11 [1,7,0,3,0,4,5,0,6,10,2] [] [] t99030 = true := by
  dsimp only [t99030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137559_ok,t137560_ok,t137561_ok,t137562_ok]
  decide +kernel
def t99029 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t99029_ok : checkTreeNode 12 85 11 [1,7,0,3,0,4,5,10,6,0,2] [] [] t99029 = true := by
  decide +kernel
def t99028 : CertTree := (.dual 34 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb5244a1024318818c2)] [])
theorem t99028_ok : checkTreeNode 12 85 11 [1,7,0,3,10,4,5,0,6,0,2] [] [] t99028 = true := by
  decide +kernel
def t99027 : CertTree := (.dual 10001 [(667,p 0x2e5a924c941c420c3c72902946),(1333,p 0x172d49264a0e21061a3148)] [])
theorem t99027_ok : checkTreeNode 12 85 11 [1,7,10,3,0,4,5,0,6,0,2] [] [] t99027 = true := by
  decide +kernel
def t99026 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t99026_ok : checkTreeNode 12 85 11 [1,7,0,3,0,4,5,0,6,0,2] [10] [] t99026 = true := by
  decide +kernel
def t99025 : CertTree := (.branch false t137554 [(2,t137555),(4,t137556),(7,t137557),(8,t137558)])
theorem t99025_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,5,0,0,8,2] [] [] t99025 = true := by
  dsimp only [t99025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137554_ok,t137555_ok,t137556_ok,t137557_ok,t137558_ok]
  decide +kernel
def t99024 : CertTree := (.branch false t137550 [(2,t137551),(4,t137552),(7,t137553)])
theorem t99024_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,5,0,8,10,2] [] [] t99024 = true := by
  dsimp only [t99024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137550_ok,t137551_ok,t137552_ok,t137553_ok]
  decide +kernel
def t99023 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t99023_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,5,10,8,0,2] [] [] t99023 = true := by
  decide +kernel
def t99022 : CertTree := (.dual 34 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb5244a1024318818c2)] [])
theorem t99022_ok : checkTreeNode 12 85 11 [1,6,0,3,10,4,5,0,8,0,2] [] [] t99022 = true := by
  decide +kernel
def t99021 : CertTree := (.dual 10001 [(667,p 0x2e5a924c941c420c3c72902946),(1333,p 0x172d49264a0e21061a3148)] [])
theorem t99021_ok : checkTreeNode 12 85 11 [1,6,10,3,0,4,5,0,8,0,2] [] [] t99021 = true := by
  decide +kernel
def t99020 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t99020_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,5,0,8,0,2] [10] [] t99020 = true := by
  decide +kernel
def t99019 : CertTree := (.branch false t137546 [(2,t137547),(4,t137548),(8,t137549)])
theorem t99019_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,5,8,0,10,2] [] [] t99019 = true := by
  dsimp only [t99019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137546_ok,t137547_ok,t137548_ok,t137549_ok]
  decide +kernel
def t99018 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t99018_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,5,8,10,0,2] [] [] t99018 = true := by
  decide +kernel
def t99017 : CertTree := (.conflictDup 3 5 6 8)
theorem t99017_ok : checkTreeNode 12 85 11 [1,6,0,3,10,4,5,8,0,0,2] [] [] t99017 = true := by
  decide +kernel
def t99016 : CertTree := (.conflictDup 2 4 6 8)
theorem t99016_ok : checkTreeNode 12 85 11 [1,6,10,3,0,4,5,8,0,0,2] [] [] t99016 = true := by
  decide +kernel
def t99015 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t99015_ok : checkTreeNode 12 85 11 [1,6,0,3,0,4,5,8,0,0,2] [10] [] t99015 = true := by
  decide +kernel
def t61091 : CertTree := (.dual 10000 [(60,p 0x1320e61e39481ca3162882),(181,p 0x1320e61e39481ca3122082),(1024,p 0x1320e61e314814a3122082),(181,p 0x1120e61e314814a3122082),(120,p 0x88e730d14a4122082),(121,p 0x2239cc14a50e1882)] [])
theorem t61091_ok : checkTreeNode 12 85 10 [1,0,7,3,0,4,0,5,9,6,2] [] [] t61091 = true := by
  decide +kernel
def t61090 : CertTree := (.advance 2 4 t99048)
theorem t61090_ok : checkTreeNode 12 85 10 [1,0,7,3,0,4,9,5,0,6,2] [] [] t61090 = true := by
  dsimp only [t61090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99048_ok]
  decide +kernel
def t61089 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t61089_ok : checkTreeNode 12 85 10 [1,0,7,3,9,4,0,5,0,6,2] [] [] t61089 = true := by
  decide +kernel
def t61088 : CertTree := (.conflictDup 0 2 2 4)
theorem t61088_ok : checkTreeNode 12 85 10 [1,9,7,3,0,4,0,5,0,6,2] [] [] t61088 = true := by
  decide +kernel
def t61087 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t61087_ok : checkTreeNode 12 85 10 [1,0,7,3,0,4,0,5,0,6,2] [9] [] t61087 = true := by
  decide +kernel
def t61086 : CertTree := (.conflictDup 7 9 9 11)
theorem t61086_ok : checkTreeNode 12 85 10 [1,7,0,3,0,4,0,5,6,9,2] [] [] t61086 = true := by
  decide +kernel
def t61085 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61085_ok : checkTreeNode 12 85 10 [1,7,0,3,0,4,9,5,6,0,2] [] [] t61085 = true := by
  decide +kernel
def t61084 : CertTree := (.dual 10001 [(455,p 0xb96a48b520b92730939441c834618830c2),(454,p 0xb96a48b520992730839439c834518828c2),(1818,p 0x5a94)] [])
theorem t61084_ok : checkTreeNode 12 85 10 [1,7,0,3,9,4,0,5,6,0,2] [] [] t61084 = true := by
  decide +kernel
def t61083 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t61083_ok : checkTreeNode 12 85 10 [1,7,9,3,0,4,0,5,6,0,2] [] [] t61083 = true := by
  decide +kernel
def t61082 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t61082_ok : checkTreeNode 12 85 10 [1,7,0,3,0,4,0,5,6,0,2] [9] [] t61082 = true := by
  decide +kernel
def t61081 : CertTree := (.advance 9 11 t99047)
theorem t61081_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,0,5,9,8,2] [] [] t61081 = true := by
  dsimp only [t61081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99047_ok]
  decide +kernel
def t61080 : CertTree := (.advance 9 11 t99046)
theorem t61080_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,9,5,0,8,2] [] [] t61080 = true := by
  dsimp only [t61080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99046_ok]
  decide +kernel
def t61079 : CertTree := (.advance 9 11 t99045)
theorem t61079_ok : checkTreeNode 12 85 10 [1,6,0,3,9,4,0,5,0,8,2] [] [] t61079 = true := by
  dsimp only [t61079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99045_ok]
  decide +kernel
def t61078 : CertTree := (.dual 10000 [(1429,p 0xb92941120e61a3148),(1428,p 0xa9294111ce61a2948)] [])
theorem t61078_ok : checkTreeNode 12 85 10 [1,6,9,3,0,4,0,5,0,8,2] [] [] t61078 = true := by
  decide +kernel
def t61077 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t61077_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,0,5,0,8,2] [9] [] t61077 = true := by
  decide +kernel
def t61076 : CertTree := (.branch false t99041 [(2,t99042),(4,t99043),(6,t99044)])
theorem t61076_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,0,5,8,9,2] [] [] t61076 = true := by
  dsimp only [t61076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99041_ok,t99042_ok,t99043_ok,t99044_ok]
  decide +kernel
def t61075 : CertTree := (.conflictDup 5 7 7 9)
theorem t61075_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,9,5,8,0,2] [] [] t61075 = true := by
  decide +kernel
def t61074 : CertTree := (.conflictDup 4 6 7 9)
theorem t61074_ok : checkTreeNode 12 85 10 [1,6,0,3,9,4,0,5,8,0,2] [] [] t61074 = true := by
  decide +kernel
def t61073 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t61073_ok : checkTreeNode 12 85 10 [1,6,9,3,0,4,0,5,8,0,2] [] [] t61073 = true := by
  decide +kernel
def t61072 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t61072_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,0,5,8,0,2] [9] [] t61072 = true := by
  decide +kernel
def t61071 : CertTree := (.branch false t99037 [(2,t99038),(4,t99039),(8,t99040)])
theorem t61071_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,8,5,0,9,2] [] [] t61071 = true := by
  dsimp only [t61071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99037_ok,t99038_ok,t99039_ok,t99040_ok]
  decide +kernel
def t61070 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61070_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,8,5,9,0,2] [] [] t61070 = true := by
  decide +kernel
def t61069 : CertTree := (.conflictDup 4 6 6 8)
theorem t61069_ok : checkTreeNode 12 85 10 [1,6,0,3,9,4,8,5,0,0,2] [] [] t61069 = true := by
  decide +kernel
def t61068 : CertTree := (.conflictDup 2 4 5 7)
theorem t61068_ok : checkTreeNode 12 85 10 [1,6,9,3,0,4,8,5,0,0,2] [] [] t61068 = true := by
  decide +kernel
def t61067 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t61067_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,8,5,0,0,2] [9] [] t61067 = true := by
  decide +kernel
def t61066 : CertTree := (.branch false t99032 [(1,t99033),(2,t99034),(4,t99035),(7,t99036)])
theorem t61066_ok : checkTreeNode 12 85 10 [1,0,0,3,0,4,5,0,7,6,2] [] [] t61066 = true := by
  dsimp only [t61066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99032_ok,t99033_ok,t99034_ok,t99035_ok,t99036_ok]
  decide +kernel
def t61065 : CertTree := (.advance 2 4 t99031)
theorem t61065_ok : checkTreeNode 12 85 10 [1,0,7,3,0,4,5,0,0,6,2] [] [] t61065 = true := by
  dsimp only [t61065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99031_ok]
  decide +kernel
def t61064 : CertTree := (.branch false t99026 [(2,t99027),(4,t99028),(7,t99029),(9,t99030)])
theorem t61064_ok : checkTreeNode 12 85 10 [1,7,0,3,0,4,5,0,6,0,2] [] [] t61064 = true := by
  dsimp only [t61064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99026_ok,t99027_ok,t99028_ok,t99029_ok,t99030_ok]
  decide +kernel
def t61063 : CertTree := (.advance 9 11 t99025)
theorem t61063_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,5,0,0,8,2] [] [] t61063 = true := by
  dsimp only [t61063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99025_ok]
  decide +kernel
def t61062 : CertTree := (.branch false t99020 [(2,t99021),(4,t99022),(7,t99023),(9,t99024)])
theorem t61062_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,5,0,8,0,2] [] [] t61062 = true := by
  dsimp only [t61062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99020_ok,t99021_ok,t99022_ok,t99023_ok,t99024_ok]
  decide +kernel
def t61061 : CertTree := (.branch false t99015 [(2,t99016),(4,t99017),(8,t99018),(9,t99019)])
theorem t61061_ok : checkTreeNode 12 85 10 [1,6,0,3,0,4,5,8,0,0,2] [] [] t61061 = true := by
  dsimp only [t61061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99015_ok,t99016_ok,t99017_ok,t99018_ok,t99019_ok]
  decide +kernel
def t32402 : CertTree := (.branch false t61087 [(1,t61088),(4,t61089),(6,t61090),(8,t61091)])
theorem t32402_ok : checkTreeNode 12 85 9 [1,0,7,3,0,4,0,5,0,6,2] [] [] t32402 = true := by
  dsimp only [t32402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61087_ok,t61088_ok,t61089_ok,t61090_ok,t61091_ok]
  decide +kernel
def t32401 : CertTree := (.branch false t61082 [(2,t61083),(4,t61084),(6,t61085),(9,t61086)])
theorem t32401_ok : checkTreeNode 12 85 9 [1,7,0,3,0,4,0,5,6,0,2] [] [] t32401 = true := by
  dsimp only [t32401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61082_ok,t61083_ok,t61084_ok,t61085_ok,t61086_ok]
  decide +kernel
def t32400 : CertTree := (.branch false t61077 [(2,t61078),(4,t61079),(6,t61080),(8,t61081)])
theorem t32400_ok : checkTreeNode 12 85 9 [1,6,0,3,0,4,0,5,0,8,2] [] [] t32400 = true := by
  dsimp only [t32400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61077_ok,t61078_ok,t61079_ok,t61080_ok,t61081_ok]
  decide +kernel
def t32399 : CertTree := (.branch false t61072 [(2,t61073),(4,t61074),(6,t61075),(9,t61076)])
theorem t32399_ok : checkTreeNode 12 85 9 [1,6,0,3,0,4,0,5,8,0,2] [] [] t32399 = true := by
  dsimp only [t32399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61072_ok,t61073_ok,t61074_ok,t61075_ok,t61076_ok]
  decide +kernel
def t32398 : CertTree := (.branch false t61067 [(2,t61068),(4,t61069),(8,t61070),(9,t61071)])
theorem t32398_ok : checkTreeNode 12 85 9 [1,6,0,3,0,4,8,5,0,0,2] [] [] t32398 = true := by
  dsimp only [t32398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61067_ok,t61068_ok,t61069_ok,t61070_ok,t61071_ok]
  decide +kernel
def t32397 : CertTree := (.dual 9999 [(833,p 0x175cb4a0a92730839441c834618830c2),(834,p 0x5c94a439ce),(1250,p 0x2e4a52)] [])
theorem t32397_ok : checkTreeNode 12 85 9 [1,6,0,3,8,4,0,5,0,0,2] [] [] t32397 = true := by
  decide +kernel
def t32396 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t32396_ok : checkTreeNode 12 85 9 [1,6,8,3,0,4,0,5,0,0,2] [] [] t32396 = true := by
  decide +kernel
def t32395 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t32395_ok : checkTreeNode 12 85 9 [1,6,0,3,0,4,0,5,0,0,2] [8] [] t32395 = true := by
  decide +kernel
def t32394 : CertTree := (.advance 5 7 t61066)
theorem t32394_ok : checkTreeNode 12 85 9 [1,0,0,3,0,4,5,0,7,6,2] [] [] t32394 = true := by
  dsimp only [t32394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61066_ok]
  decide +kernel
def t32393 : CertTree := (.advance 5 7 t61065)
theorem t32393_ok : checkTreeNode 12 85 9 [1,0,7,3,0,4,5,0,0,6,2] [] [] t32393 = true := by
  dsimp only [t32393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61065_ok]
  decide +kernel
def t32392 : CertTree := (.advance 5 7 t61064)
theorem t32392_ok : checkTreeNode 12 85 9 [1,7,0,3,0,4,5,0,6,0,2] [] [] t32392 = true := by
  dsimp only [t32392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61064_ok]
  decide +kernel
def t32391 : CertTree := (.advance 5 7 t61063)
theorem t32391_ok : checkTreeNode 12 85 9 [1,6,0,3,0,4,5,0,0,8,2] [] [] t32391 = true := by
  dsimp only [t32391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61063_ok]
  decide +kernel
def t32390 : CertTree := (.advance 5 7 t61062)
theorem t32390_ok : checkTreeNode 12 85 9 [1,6,0,3,0,4,5,0,8,0,2] [] [] t32390 = true := by
  dsimp only [t32390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61062_ok]
  decide +kernel
def t32389 : CertTree := (.advance 5 7 t61061)
theorem t32389_ok : checkTreeNode 12 85 9 [1,6,0,3,0,4,5,8,0,0,2] [] [] t32389 = true := by
  dsimp only [t32389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61061_ok]
  decide +kernel
def t32388 : CertTree := (.dual 9998 [(769,p 0x175d72d0712830841442083c618830c2),(769,p 0xba64210),(1154,p 0x2e4a52)] [])
theorem t32388_ok : checkTreeNode 12 85 9 [1,6,0,3,8,4,5,0,0,0,2] [] [] t32388 = true := by
  decide +kernel
def t32387 : CertTree := (.dual 10001 [(1429,p 0x2eba64a0e21061e3148),(714,p 0x175d121071a2948),(714,p 0x5d344841c294a)] [])
theorem t32387_ok : checkTreeNode 12 85 9 [1,6,8,3,0,4,5,0,0,0,2] [] [] t32387 = true := by
  decide +kernel
def t32386 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t32386_ok : checkTreeNode 12 85 9 [1,6,0,3,0,4,5,0,0,0,2] [8] [] t32386 = true := by
  decide +kernel
def t16221 : CertTree := (.dual 10000 [(417,p 0x2649cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t16221_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,0,5,7,6,2] [] [] t16221 = true := by
  decide +kernel
def t16220 : CertTree := (.dual 9998 [(333,p 0xb96940b49c5a4c44829079a3082),(500,p 0xb96940b49c5a4c4482906922082),(834,p 0x48a1082),(1000,p 0xa1082)] [])
theorem t16220_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,7,5,0,6,2] [] [] t16220 = true := by
  decide +kernel
def t16219 : CertTree := (.dual 3333 [(22,p 0xb9694172ce612728939069a3082),(241,p 0xb96941724e610728839069a3082),(88,p 0xb92940739c48a1082),(263,p 0x25290a1082)] [])
theorem t16219_ok : checkTreeNode 12 85 8 [1,0,0,3,7,4,0,5,0,6,2] [] [] t16219 = true := by
  decide +kernel
def t16218 : CertTree := (.advance 9 11 t32402)
theorem t16218_ok : checkTreeNode 12 85 8 [1,0,7,3,0,4,0,5,0,6,2] [] [] t16218 = true := by
  dsimp only [t16218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32402_ok]
  decide +kernel
def t16217 : CertTree := (.conflictDup 0 2 9 11)
theorem t16217_ok : checkTreeNode 12 85 8 [1,7,0,3,0,4,0,5,0,6,2] [] [] t16217 = true := by
  decide +kernel
def t16216 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t16216_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,0,5,0,6,2] [7] [] t16216 = true := by
  decide +kernel
def t16215 : CertTree := (.dual 10000 [(417,p 0x2649cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t16215_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,0,5,6,7,2] [] [] t16215 = true := by
  decide +kernel
def t16214 : CertTree := (.conflictDup 5 7 7 9)
theorem t16214_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,7,5,6,0,2] [] [] t16214 = true := by
  decide +kernel
def t16213 : CertTree := (.conflictDup 4 6 7 9)
theorem t16213_ok : checkTreeNode 12 85 8 [1,0,0,3,7,4,0,5,6,0,2] [] [] t16213 = true := by
  decide +kernel
def t16212 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314814a3122082)] [])
theorem t16212_ok : checkTreeNode 12 85 8 [1,0,7,3,0,4,0,5,6,0,2] [] [] t16212 = true := by
  decide +kernel
def t16211 : CertTree := (.advance 0 2 t32401)
theorem t16211_ok : checkTreeNode 12 85 8 [1,7,0,3,0,4,0,5,6,0,2] [] [] t16211 = true := by
  dsimp only [t16211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32401_ok]
  decide +kernel
def t16210 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc4472906962882),(1,p 0x2e5a922d482641cc3c62905922082),(2,p 0x2e5a922d482241cc3c62904922082),(3,p 0x172d492239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t16210_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,0,5,6,0,2] [7] [] t16210 = true := by
  decide +kernel
def t16209 : CertTree := (.branch false t32395 [(2,t32396),(4,t32397),(6,t32398),(8,t32399),(9,t32400)])
theorem t16209_ok : checkTreeNode 12 85 8 [1,6,0,3,0,4,0,5,0,0,2] [] [] t16209 = true := by
  dsimp only [t16209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32395_ok,t32396_ok,t32397_ok,t32398_ok,t32399_ok,t32400_ok]
  decide +kernel
def t16208 : CertTree := (.advance 9 11 t32394)
theorem t16208_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,5,0,7,6,2] [] [] t16208 = true := by
  dsimp only [t16208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32394_ok]
  decide +kernel
def t16207 : CertTree := (.dual 9998 [(333,p 0xb96940b49c5a4c44829079a3082),(500,p 0xb96940b49c5a4c4482906922082),(834,p 0x48a1082),(1000,p 0xa1082)] [])
theorem t16207_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,5,7,0,6,2] [] [] t16207 = true := by
  decide +kernel
def t16206 : CertTree := (.dual 10000 [(51,p 0xbae5a0e2d0616828a41089e3882),(306,p 0xbae5a0e2d0616828841089e3882),(51,p 0xbae5a0e2d0616828841079a3082),(1208,p 0x1744841c38e1882),(51,p 0x1721080a1082),(136,p 0x21080a1082)] [])
theorem t16206_ok : checkTreeNode 12 85 8 [1,0,0,3,7,4,5,0,0,6,2] [] [] t16206 = true := by
  decide +kernel
def t16205 : CertTree := (.advance 9 11 t32393)
theorem t16205_ok : checkTreeNode 12 85 8 [1,0,7,3,0,4,5,0,0,6,2] [] [] t16205 = true := by
  dsimp only [t16205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32393_ok]
  decide +kernel
def t16204 : CertTree := (.conflictDup 0 2 9 11)
theorem t16204_ok : checkTreeNode 12 85 8 [1,7,0,3,0,4,5,0,0,6,2] [] [] t16204 = true := by
  decide +kernel
def t16203 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t16203_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,5,0,0,6,2] [7] [] t16203 = true := by
  decide +kernel
def t16202 : CertTree := (.conflictDup 5 7 9 11)
theorem t16202_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,5,0,6,7,2] [] [] t16202 = true := by
  decide +kernel
def t16201 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t16201_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,5,7,6,0,2] [] [] t16201 = true := by
  decide +kernel
def t16200 : CertTree := (.dual 9998 [(294,p 0x172d492e5a0e290614828841079a3082),(294,p 0xb96a497290712830941469a3082),(294,p 0x2e5a924c841c38e1882),(294,p 0xb96a48942038e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t16200_ok : checkTreeNode 12 85 8 [1,0,0,3,7,4,5,0,6,0,2] [] [] t16200 = true := by
  decide +kernel
def t16199 : CertTree := (.dual 8 [(1,p 0x172d492e4a0e25061e394818a3122082),(1,p 0x2d4a0a1082)] [])
theorem t16199_ok : checkTreeNode 12 85 8 [1,0,7,3,0,4,5,0,6,0,2] [] [] t16199 = true := by
  decide +kernel
def t16198 : CertTree := (.advance 0 2 t32392)
theorem t16198_ok : checkTreeNode 12 85 8 [1,7,0,3,0,4,5,0,6,0,2] [] [] t16198 = true := by
  dsimp only [t16198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32392_ok]
  decide +kernel
def t16197 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t16197_ok : checkTreeNode 12 85 8 [1,0,0,3,0,4,5,0,6,0,2] [7] [] t16197 = true := by
  decide +kernel
def t16196 : CertTree := (.branch false t32386 [(2,t32387),(4,t32388),(7,t32389),(8,t32390),(9,t32391)])
theorem t16196_ok : checkTreeNode 12 85 8 [1,6,0,3,0,4,5,0,0,0,2] [] [] t16196 = true := by
  dsimp only [t16196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32386_ok,t32387_ok,t32388_ok,t32389_ok,t32390_ok,t32391_ok]
  decide +kernel
def t7482 : CertTree := (.branch false t16216 [(1,t16217),(2,t16218),(4,t16219),(6,t16220),(8,t16221)])
theorem t7482_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,0,5,0,6,2] [] [] t7482 = true := by
  dsimp only [t7482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16216_ok,t16217_ok,t16218_ok,t16219_ok,t16220_ok,t16221_ok]
  decide +kernel
def t7481 : CertTree := (.branch false t16210 [(1,t16211),(2,t16212),(4,t16213),(6,t16214),(9,t16215)])
theorem t7481_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,0,5,6,0,2] [] [] t7481 = true := by
  dsimp only [t7481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16210_ok,t16211_ok,t16212_ok,t16213_ok,t16214_ok,t16215_ok]
  decide +kernel
def t7480 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t7480_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,6,5,0,0,2] [] [] t7480 = true := by
  decide +kernel
def t7479 : CertTree := (.dual 10000 [(278,p 0x2eb96941324e610728839069a3082),(555,p 0x2eb96941324e61072873906922082),(278,p 0x2eb96941320e61072873906922082),(93,p 0x5d725280a1082),(1018,p 0x1725290a1082)] [])
theorem t7479_ok : checkTreeNode 12 85 7 [1,0,0,3,6,4,0,5,0,0,2] [] [] t7479 = true := by
  decide +kernel
def t7478 : CertTree := (.dual 10002 [(306,p 0x2eb9694172ce622414820a31a3082),(612,p 0x2eb96941320e61a314814a3122082),(409,p 0x2eb94941120e61a314814a3122082),(408,p 0x5a941ce70a1082)] [])
theorem t7478_ok : checkTreeNode 12 85 7 [1,0,6,3,0,4,0,5,0,0,2] [] [] t7478 = true := by
  decide +kernel
def t7477 : CertTree := (.advance 0 2 t16209)
theorem t7477_ok : checkTreeNode 12 85 7 [1,6,0,3,0,4,0,5,0,0,2] [] [] t7477 = true := by
  dsimp only [t7477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16209_ok]
  decide +kernel
def t7476 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc4472906962882),(1,p 0x5d72d282641cc3c62905922082),(2,p 0x5d72d282241cc3c62904922082),(3,p 0x172d292239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t7476_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,0,5,0,0,2] [6] [] t7476 = true := by
  decide +kernel
def t7475 : CertTree := (.branch false t16203 [(1,t16204),(2,t16205),(4,t16206),(7,t16207),(8,t16208)])
theorem t7475_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,5,0,0,6,2] [] [] t7475 = true := by
  dsimp only [t7475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16203_ok,t16204_ok,t16205_ok,t16206_ok,t16207_ok,t16208_ok]
  decide +kernel
def t7474 : CertTree := (.branch false t16197 [(1,t16198),(2,t16199),(4,t16200),(7,t16201),(9,t16202)])
theorem t7474_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,5,0,6,0,2] [] [] t7474 = true := by
  dsimp only [t7474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16197_ok,t16198_ok,t16199_ok,t16200_ok,t16201_ok,t16202_ok]
  decide +kernel
def t7473 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t7473_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,5,6,0,0,2] [] [] t7473 = true := by
  decide +kernel
def t7472 : CertTree := (.conflictDup 3 5 5 7)
theorem t7472_ok : checkTreeNode 12 85 7 [1,0,0,3,6,4,5,0,0,0,2] [] [] t7472 = true := by
  decide +kernel
def t7471 : CertTree := (.conflictDup 2 4 5 7)
theorem t7471_ok : checkTreeNode 12 85 7 [1,0,6,3,0,4,5,0,0,0,2] [] [] t7471 = true := by
  decide +kernel
def t7470 : CertTree := (.advance 0 2 t16196)
theorem t7470_ok : checkTreeNode 12 85 7 [1,6,0,3,0,4,5,0,0,0,2] [] [] t7470 = true := by
  dsimp only [t7470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16196_ok]
  decide +kernel
def t7469 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c4472906962882),(1,p 0x5d75c941c420c3c62905922082),(2,p 0x5d75c841c420c3c62904922082),(3,p 0x2eba2420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t7469_ok : checkTreeNode 12 85 7 [1,0,0,3,0,4,5,0,0,0,2] [6] [] t7469 = true := by
  decide +kernel
def t2918 : CertTree := (.branch false t7476 [(1,t7477),(2,t7478),(4,t7479),(6,t7480),(8,t7481),(9,t7482)])
theorem t2918_ok : checkTreeNode 12 85 6 [1,0,0,3,0,4,0,5,0,0,2] [] [] t2918 = true := by
  dsimp only [t2918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7476_ok,t7477_ok,t7478_ok,t7479_ok,t7480_ok,t7481_ok,t7482_ok]
  decide +kernel
def t2917 : CertTree := (.branch false t7469 [(1,t7470),(2,t7471),(4,t7472),(7,t7473),(8,t7474),(9,t7475)])
theorem t2917_ok : checkTreeNode 12 85 6 [1,0,0,3,0,4,5,0,0,0,2] [] [] t2917 = true := by
  dsimp only [t2917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7469_ok,t7470_ok,t7471_ok,t7472_ok,t7473_ok,t7474_ok,t7475_ok]
  decide +kernel
end Pure12L85
