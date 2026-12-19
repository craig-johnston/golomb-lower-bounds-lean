import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208356 : CertTree := (.conflictDup 0 6 6 10)
theorem t208356_ok : checkTreeNode 12 85 16 [1,4,15,2,9,8,14,12,6,7,3] [] [] t208356 = true := by
  decide +kernel
def t208355 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208355_ok : checkTreeNode 12 85 16 [1,4,0,2,9,8,14,12,6,7,3] [15] [] t208355 = true := by
  decide +kernel
def t202008 : CertTree := (.conflictDup 3 6 7 10)
theorem t202008_ok : checkTreeNode 12 85 15 [1,4,0,2,9,14,8,12,6,7,3] [] [] t202008 = true := by
  decide +kernel
def t202007 : CertTree := (.conflictDup 2 4 8 11)
theorem t202007_ok : checkTreeNode 12 85 15 [1,4,14,2,9,0,8,12,6,7,3] [] [] t202007 = true := by
  decide +kernel
def t202006 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202006_ok : checkTreeNode 12 85 15 [1,4,0,2,9,0,8,12,6,7,3] [14] [] t202006 = true := by
  decide +kernel
def t202005 : CertTree := (.conflictDup 5 7 7 9)
theorem t202005_ok : checkTreeNode 12 85 15 [1,4,0,2,9,12,8,14,6,7,3] [] [] t202005 = true := by
  decide +kernel
def t202004 : CertTree := (.conflictDup 2 4 8 11)
theorem t202004_ok : checkTreeNode 12 85 15 [1,4,14,2,9,12,8,0,6,7,3] [] [] t202004 = true := by
  decide +kernel
def t202003 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202003_ok : checkTreeNode 12 85 15 [1,4,0,2,9,12,8,0,6,7,3] [14] [] t202003 = true := by
  decide +kernel
def t202002 : CertTree := (.branch false t208355 [(2,t208356)])
theorem t202002_ok : checkTreeNode 12 85 15 [1,4,0,2,9,8,14,12,6,7,3] [] [] t202002 = true := by
  dsimp only [t202002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208355_ok,t208356_ok]
  decide +kernel
def t202001 : CertTree := (.conflictDup 2 4 8 11)
theorem t202001_ok : checkTreeNode 12 85 15 [1,4,14,2,9,8,0,12,6,7,3] [] [] t202001 = true := by
  decide +kernel
def t202000 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202000_ok : checkTreeNode 12 85 15 [1,4,0,2,9,8,0,12,6,7,3] [14] [] t202000 = true := by
  decide +kernel
def t201999 : CertTree := (.conflictDup 5 7 7 9)
theorem t201999_ok : checkTreeNode 12 85 15 [1,4,0,2,9,8,12,14,6,7,3] [] [] t201999 = true := by
  decide +kernel
def t201998 : CertTree := (.conflictDup 2 4 8 11)
theorem t201998_ok : checkTreeNode 12 85 15 [1,4,14,2,9,8,12,0,6,7,3] [] [] t201998 = true := by
  decide +kernel
def t201997 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201997_ok : checkTreeNode 12 85 15 [1,4,0,2,9,8,12,0,6,7,3] [14] [] t201997 = true := by
  decide +kernel
def t201996 : CertTree := (.conflictDup 5 7 7 11)
theorem t201996_ok : checkTreeNode 12 85 15 [1,4,0,2,8,11,14,7,6,9,3] [] [] t201996 = true := by
  decide +kernel
def t201995 : CertTree := (.conflictDup 1 3 8 11)
theorem t201995_ok : checkTreeNode 12 85 15 [1,4,14,2,8,11,0,7,6,9,3] [] [] t201995 = true := by
  decide +kernel
def t201994 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201994_ok : checkTreeNode 12 85 15 [1,4,0,2,8,11,0,7,6,9,3] [14] [] t201994 = true := by
  decide +kernel
def t187621 : CertTree := (.branch false t202006 [(2,t202007),(5,t202008)])
theorem t187621_ok : checkTreeNode 12 85 14 [1,4,0,2,9,0,8,12,6,7,3] [] [] t187621 = true := by
  dsimp only [t187621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202006_ok,t202007_ok,t202008_ok]
  decide +kernel
def t187620 : CertTree := (.branch false t202003 [(2,t202004),(7,t202005)])
theorem t187620_ok : checkTreeNode 12 85 14 [1,4,0,2,9,12,8,0,6,7,3] [] [] t187620 = true := by
  dsimp only [t187620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202003_ok,t202004_ok,t202005_ok]
  decide +kernel
def t187619 : CertTree := (.branch false t202000 [(2,t202001),(6,t202002)])
theorem t187619_ok : checkTreeNode 12 85 14 [1,4,0,2,9,8,0,12,6,7,3] [] [] t187619 = true := by
  dsimp only [t187619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202000_ok,t202001_ok,t202002_ok]
  decide +kernel
def t187618 : CertTree := (.branch false t201997 [(2,t201998),(7,t201999)])
theorem t187618_ok : checkTreeNode 12 85 14 [1,4,0,2,9,8,12,0,6,7,3] [] [] t187618 = true := by
  dsimp only [t187618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201997_ok,t201998_ok,t201999_ok]
  decide +kernel
def t187617 : CertTree := (.branch false t201994 [(2,t201995),(6,t201996)])
theorem t187617_ok : checkTreeNode 12 85 14 [1,4,0,2,8,11,0,7,6,9,3] [] [] t187617 = true := by
  dsimp only [t187617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201994_ok,t201995_ok,t201996_ok]
  decide +kernel
def t187616 : CertTree := (.conflictDup 4 6 7 9)
theorem t187616_ok : checkTreeNode 12 85 14 [1,4,0,2,10,9,7,13,6,8,3] [] [] t187616 = true := by
  decide +kernel
def t187615 : CertTree := (.conflictDup 1 3 8 11)
theorem t187615_ok : checkTreeNode 12 85 14 [1,4,13,2,10,9,7,0,6,8,3] [] [] t187615 = true := by
  decide +kernel
def t187614 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187614_ok : checkTreeNode 12 85 14 [1,4,0,2,10,9,7,0,6,8,3] [13] [] t187614 = true := by
  decide +kernel
def t160151 : CertTree := (.conflictDup 4 6 7 10)
theorem t160151_ok : checkTreeNode 12 85 13 [1,4,0,2,12,9,11,8,6,7,3] [] [] t160151 = true := by
  decide +kernel
def t160150 : CertTree := (.conflictDup 1 3 8 11)
theorem t160150_ok : checkTreeNode 12 85 13 [1,4,12,2,0,9,11,8,6,7,3] [] [] t160150 = true := by
  decide +kernel
def t160149 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160149_ok : checkTreeNode 12 85 13 [1,4,0,2,0,9,11,8,6,7,3] [12] [] t160149 = true := by
  decide +kernel
def t160148 : CertTree := (.advance 8 10 t187621)
theorem t160148_ok : checkTreeNode 12 85 13 [1,4,0,2,9,0,8,12,6,7,3] [] [] t160148 = true := by
  dsimp only [t160148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187621_ok]
  decide +kernel
def t160147 : CertTree := (.advance 8 10 t187620)
theorem t160147_ok : checkTreeNode 12 85 13 [1,4,0,2,9,12,8,0,6,7,3] [] [] t160147 = true := by
  dsimp only [t160147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187620_ok]
  decide +kernel
def t160146 : CertTree := (.conflictDup 1 3 8 11)
theorem t160146_ok : checkTreeNode 12 85 13 [1,4,12,2,9,0,8,0,6,7,3] [] [] t160146 = true := by
  decide +kernel
def t160145 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160145_ok : checkTreeNode 12 85 13 [1,4,0,2,9,0,8,0,6,7,3] [12] [] t160145 = true := by
  decide +kernel
def t160144 : CertTree := (.conflictDup 3 6 7 10)
theorem t160144_ok : checkTreeNode 12 85 13 [1,4,0,2,12,8,11,9,6,7,3] [] [] t160144 = true := by
  decide +kernel
def t160143 : CertTree := (.conflictDup 1 3 8 11)
theorem t160143_ok : checkTreeNode 12 85 13 [1,4,12,2,0,8,11,9,6,7,3] [] [] t160143 = true := by
  decide +kernel
def t160142 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160142_ok : checkTreeNode 12 85 13 [1,4,0,2,0,8,11,9,6,7,3] [12] [] t160142 = true := by
  decide +kernel
def t160141 : CertTree := (.advance 8 10 t187619)
theorem t160141_ok : checkTreeNode 12 85 13 [1,4,0,2,9,8,0,12,6,7,3] [] [] t160141 = true := by
  dsimp only [t160141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187619_ok]
  decide +kernel
def t160140 : CertTree := (.advance 8 10 t187618)
theorem t160140_ok : checkTreeNode 12 85 13 [1,4,0,2,9,8,12,0,6,7,3] [] [] t160140 = true := by
  dsimp only [t160140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187618_ok]
  decide +kernel
def t160139 : CertTree := (.conflictDup 1 3 8 11)
theorem t160139_ok : checkTreeNode 12 85 13 [1,4,12,2,9,8,0,0,6,7,3] [] [] t160139 = true := by
  decide +kernel
def t160138 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t160138_ok : checkTreeNode 12 85 13 [1,4,0,2,9,8,0,0,6,7,3] [12] [] t160138 = true := by
  decide +kernel
def t160137 : CertTree := (.advance 7 9 t187617)
theorem t160137_ok : checkTreeNode 12 85 13 [1,4,0,2,8,11,0,7,6,9,3] [] [] t160137 = true := by
  dsimp only [t160137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187617_ok]
  decide +kernel
def t160136 : CertTree := (.branch false t187614 [(2,t187615),(7,t187616)])
theorem t160136_ok : checkTreeNode 12 85 13 [1,4,0,2,10,9,7,0,6,8,3] [] [] t160136 = true := by
  dsimp only [t160136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187614_ok,t187615_ok,t187616_ok]
  decide +kernel
def t160135 : CertTree := (.conflictDup 3 6 6 8)
theorem t160135_ok : checkTreeNode 12 85 13 [1,4,0,2,7,11,12,8,6,10,3] [] [] t160135 = true := by
  decide +kernel
def t160134 : CertTree := (.conflictDup 0 4 8 11)
theorem t160134_ok : checkTreeNode 12 85 13 [1,4,12,2,7,11,0,8,6,10,3] [] [] t160134 = true := by
  decide +kernel
def t160133 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160133_ok : checkTreeNode 12 85 13 [1,4,0,2,7,11,0,8,6,10,3] [12] [] t160133 = true := by
  decide +kernel
def t121625 : CertTree := (.branch false t160149 [(2,t160150),(4,t160151)])
theorem t121625_ok : checkTreeNode 12 85 12 [1,4,0,2,0,9,11,8,6,7,3] [] [] t121625 = true := by
  dsimp only [t121625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160149_ok,t160150_ok,t160151_ok]
  decide +kernel
def t121624 : CertTree := (.conflictDup 3 5 8 10)
theorem t121624_ok : checkTreeNode 12 85 12 [1,4,0,2,11,9,0,8,6,7,3] [] [] t121624 = true := by
  decide +kernel
def t121623 : CertTree := (.conflictDup 0 3 8 11)
theorem t121623_ok : checkTreeNode 12 85 12 [1,4,11,2,0,9,0,8,6,7,3] [] [] t121623 = true := by
  decide +kernel
def t121622 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121622_ok : checkTreeNode 12 85 12 [1,4,0,2,0,9,0,8,6,7,3] [11] [] t121622 = true := by
  decide +kernel
def t121621 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t121621_ok : checkTreeNode 12 85 12 [1,4,0,2,0,11,8,9,6,7,3] [] [] t121621 = true := by
  decide +kernel
def t121620 : CertTree := (.conflictDup 3 5 8 10)
theorem t121620_ok : checkTreeNode 12 85 12 [1,4,0,2,11,0,8,9,6,7,3] [] [] t121620 = true := by
  decide +kernel
def t121619 : CertTree := (.conflictDup 0 3 8 11)
theorem t121619_ok : checkTreeNode 12 85 12 [1,4,11,2,0,0,8,9,6,7,3] [] [] t121619 = true := by
  decide +kernel
def t121618 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121618_ok : checkTreeNode 12 85 12 [1,4,0,2,0,0,8,9,6,7,3] [11] [] t121618 = true := by
  decide +kernel
def t121617 : CertTree := (.conflictDup 5 7 7 9)
theorem t121617_ok : checkTreeNode 12 85 12 [1,4,0,2,0,9,8,11,6,7,3] [] [] t121617 = true := by
  decide +kernel
def t121616 : CertTree := (.conflictDup 3 5 8 10)
theorem t121616_ok : checkTreeNode 12 85 12 [1,4,0,2,11,9,8,0,6,7,3] [] [] t121616 = true := by
  decide +kernel
def t121615 : CertTree := (.conflictDup 0 3 8 11)
theorem t121615_ok : checkTreeNode 12 85 12 [1,4,11,2,0,9,8,0,6,7,3] [] [] t121615 = true := by
  decide +kernel
def t121614 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121614_ok : checkTreeNode 12 85 12 [1,4,0,2,0,9,8,0,6,7,3] [11] [] t121614 = true := by
  decide +kernel
def t121613 : CertTree := (.branch false t160145 [(2,t160146),(5,t160147),(7,t160148)])
theorem t121613_ok : checkTreeNode 12 85 12 [1,4,0,2,9,0,8,0,6,7,3] [] [] t121613 = true := by
  dsimp only [t121613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160145_ok,t160146_ok,t160147_ok,t160148_ok]
  decide +kernel
def t121612 : CertTree := (.branch false t160142 [(2,t160143),(4,t160144)])
theorem t121612_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,11,9,6,7,3] [] [] t121612 = true := by
  dsimp only [t121612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160142_ok,t160143_ok,t160144_ok]
  decide +kernel
def t121611 : CertTree := (.conflictDup 3 5 8 10)
theorem t121611_ok : checkTreeNode 12 85 12 [1,4,0,2,11,8,0,9,6,7,3] [] [] t121611 = true := by
  decide +kernel
def t121610 : CertTree := (.conflictDup 0 3 8 11)
theorem t121610_ok : checkTreeNode 12 85 12 [1,4,11,2,0,8,0,9,6,7,3] [] [] t121610 = true := by
  decide +kernel
def t121609 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121609_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,0,9,6,7,3] [11] [] t121609 = true := by
  decide +kernel
def t121608 : CertTree := (.conflictDup 5 7 7 9)
theorem t121608_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,9,11,6,7,3] [] [] t121608 = true := by
  decide +kernel
def t121607 : CertTree := (.conflictDup 3 5 8 10)
theorem t121607_ok : checkTreeNode 12 85 12 [1,4,0,2,11,8,9,0,6,7,3] [] [] t121607 = true := by
  decide +kernel
def t121606 : CertTree := (.conflictDup 0 3 8 11)
theorem t121606_ok : checkTreeNode 12 85 12 [1,4,11,2,0,8,9,0,6,7,3] [] [] t121606 = true := by
  decide +kernel
def t121605 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121605_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,9,0,6,7,3] [11] [] t121605 = true := by
  decide +kernel
def t121604 : CertTree := (.branch false t160138 [(2,t160139),(6,t160140),(7,t160141)])
theorem t121604_ok : checkTreeNode 12 85 12 [1,4,0,2,9,8,0,0,6,7,3] [] [] t121604 = true := by
  dsimp only [t121604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160138_ok,t160139_ok,t160140_ok,t160141_ok]
  decide +kernel
def t121603 : CertTree := (.conflictDup 6 8 8 11)
theorem t121603_ok : checkTreeNode 12 85 12 [1,4,0,2,8,0,11,7,6,9,3] [] [] t121603 = true := by
  decide +kernel
def t121602 : CertTree := (.advance 9 11 t160137)
theorem t121602_ok : checkTreeNode 12 85 12 [1,4,0,2,8,11,0,7,6,9,3] [] [] t121602 = true := by
  dsimp only [t121602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160137_ok]
  decide +kernel
def t121601 : CertTree := (.conflictDup 0 4 8 11)
theorem t121601_ok : checkTreeNode 12 85 12 [1,4,11,2,8,0,0,7,6,9,3] [] [] t121601 = true := by
  decide +kernel
def t121600 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t121600_ok : checkTreeNode 12 85 12 [1,4,0,2,8,0,0,7,6,9,3] [11] [] t121600 = true := by
  decide +kernel
def t121599 : CertTree := (.conflictDup 4 6 8 10)
theorem t121599_ok : checkTreeNode 12 85 12 [1,4,0,2,8,9,0,7,6,11,3] [] [] t121599 = true := by
  decide +kernel
def t121598 : CertTree := (.dual 9996 [(417,p 0x172d4916a40b51c5a8c34618830c2),(416,p 0x5cb5245a9034618830c2)] [])
theorem t121598_ok : checkTreeNode 12 85 12 [1,4,0,2,8,9,11,7,6,0,3] [] [] t121598 = true := by
  decide +kernel
def t121597 : CertTree := (.conflictDup 2 4 7 9)
theorem t121597_ok : checkTreeNode 12 85 12 [1,4,11,2,8,9,0,7,6,0,3] [] [] t121597 = true := by
  decide +kernel
def t121596 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t121596_ok : checkTreeNode 12 85 12 [1,4,0,2,8,9,0,7,6,0,3] [11] [] t121596 = true := by
  decide +kernel
def t121595 : CertTree := (.advance 3 5 t160136)
theorem t121595_ok : checkTreeNode 12 85 12 [1,4,0,2,10,9,7,0,6,8,3] [] [] t121595 = true := by
  dsimp only [t121595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160136_ok]
  decide +kernel
def t121594 : CertTree := (.conflictDup 6 8 8 11)
theorem t121594_ok : checkTreeNode 12 85 12 [1,4,0,2,8,0,7,11,6,9,3] [] [] t121594 = true := by
  decide +kernel
def t121593 : CertTree := (.conflictDup 5 7 8 11)
theorem t121593_ok : checkTreeNode 12 85 12 [1,4,0,2,8,11,7,0,6,9,3] [] [] t121593 = true := by
  decide +kernel
def t121592 : CertTree := (.conflictDup 0 4 8 11)
theorem t121592_ok : checkTreeNode 12 85 12 [1,4,11,2,8,0,7,0,6,9,3] [] [] t121592 = true := by
  decide +kernel
def t121591 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t121591_ok : checkTreeNode 12 85 12 [1,4,0,2,8,0,7,0,6,9,3] [11] [] t121591 = true := by
  decide +kernel
def t121590 : CertTree := (.conflictDup 4 6 8 10)
theorem t121590_ok : checkTreeNode 12 85 12 [1,4,0,2,8,9,7,0,6,11,3] [] [] t121590 = true := by
  decide +kernel
def t121589 : CertTree := (.conflictDup 4 6 7 9)
theorem t121589_ok : checkTreeNode 12 85 12 [1,4,0,2,8,9,7,11,6,0,3] [] [] t121589 = true := by
  decide +kernel
def t121588 : CertTree := (.conflictDup 0 3 5 7)
theorem t121588_ok : checkTreeNode 12 85 12 [1,4,11,2,8,9,7,0,6,0,3] [] [] t121588 = true := by
  decide +kernel
def t121587 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t121587_ok : checkTreeNode 12 85 12 [1,4,0,2,8,9,7,0,6,0,3] [11] [] t121587 = true := by
  decide +kernel
def t121586 : CertTree := (.conflictDup 6 8 8 11)
theorem t121586_ok : checkTreeNode 12 85 12 [1,4,0,2,7,0,11,8,6,10,3] [] [] t121586 = true := by
  decide +kernel
def t121585 : CertTree := (.branch false t160133 [(2,t160134),(6,t160135)])
theorem t121585_ok : checkTreeNode 12 85 12 [1,4,0,2,7,11,0,8,6,10,3] [] [] t121585 = true := by
  dsimp only [t121585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160133_ok,t160134_ok,t160135_ok]
  decide +kernel
def t121584 : CertTree := (.conflictDup 2 4 9 11)
theorem t121584_ok : checkTreeNode 12 85 12 [1,4,11,2,7,0,0,8,6,10,3] [] [] t121584 = true := by
  decide +kernel
def t121583 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t121583_ok : checkTreeNode 12 85 12 [1,4,0,2,7,0,0,8,6,10,3] [11] [] t121583 = true := by
  decide +kernel
def t121582 : CertTree := (.conflictDup 6 8 8 11)
theorem t121582_ok : checkTreeNode 12 85 12 [1,4,0,2,7,0,8,11,6,10,3] [] [] t121582 = true := by
  decide +kernel
def t121581 : CertTree := (.conflictDup 5 7 8 11)
theorem t121581_ok : checkTreeNode 12 85 12 [1,4,0,2,7,11,8,0,6,10,3] [] [] t121581 = true := by
  decide +kernel
def t121580 : CertTree := (.conflictDup 2 4 9 11)
theorem t121580_ok : checkTreeNode 12 85 12 [1,4,11,2,7,0,8,0,6,10,3] [] [] t121580 = true := by
  decide +kernel
def t121579 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t121579_ok : checkTreeNode 12 85 12 [1,4,0,2,7,0,8,0,6,10,3] [11] [] t121579 = true := by
  decide +kernel
def t121578 : CertTree := (.conflictDup 3 6 7 9)
theorem t121578_ok : checkTreeNode 12 85 12 [1,4,0,2,7,8,0,11,6,10,3] [] [] t121578 = true := by
  decide +kernel
def t121577 : CertTree := (.conflictDup 5 7 8 11)
theorem t121577_ok : checkTreeNode 12 85 12 [1,4,0,2,7,8,11,0,6,10,3] [] [] t121577 = true := by
  decide +kernel
def t121576 : CertTree := (.conflictDup 2 4 9 11)
theorem t121576_ok : checkTreeNode 12 85 12 [1,4,11,2,7,8,0,0,6,10,3] [] [] t121576 = true := by
  decide +kernel
def t121575 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t121575_ok : checkTreeNode 12 85 12 [1,4,0,2,7,8,0,0,6,10,3] [11] [] t121575 = true := by
  decide +kernel
def t84693 : CertTree := (.branch false t121622 [(2,t121623),(4,t121624),(6,t121625)])
theorem t84693_ok : checkTreeNode 12 85 11 [1,4,0,2,0,9,0,8,6,7,3] [] [] t84693 = true := by
  dsimp only [t84693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121622_ok,t121623_ok,t121624_ok,t121625_ok]
  decide +kernel
def t84692 : CertTree := (.branch false t121618 [(2,t121619),(4,t121620),(5,t121621)])
theorem t84692_ok : checkTreeNode 12 85 11 [1,4,0,2,0,0,8,9,6,7,3] [] [] t84692 = true := by
  dsimp only [t84692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121618_ok,t121619_ok,t121620_ok,t121621_ok]
  decide +kernel
def t84691 : CertTree := (.branch false t121614 [(2,t121615),(4,t121616),(7,t121617)])
theorem t84691_ok : checkTreeNode 12 85 11 [1,4,0,2,0,9,8,0,6,7,3] [] [] t84691 = true := by
  dsimp only [t84691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121614_ok,t121615_ok,t121616_ok,t121617_ok]
  decide +kernel
def t84690 : CertTree := (.advance 3 5 t121613)
theorem t84690_ok : checkTreeNode 12 85 11 [1,4,0,2,9,0,8,0,6,7,3] [] [] t84690 = true := by
  dsimp only [t84690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121613_ok]
  decide +kernel
def t84689 : CertTree := (.branch false t121609 [(2,t121610),(4,t121611),(6,t121612)])
theorem t84689_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,0,9,6,7,3] [] [] t84689 = true := by
  dsimp only [t84689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121609_ok,t121610_ok,t121611_ok,t121612_ok]
  decide +kernel
def t84688 : CertTree := (.branch false t121605 [(2,t121606),(4,t121607),(7,t121608)])
theorem t84688_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,9,0,6,7,3] [] [] t84688 = true := by
  dsimp only [t84688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121605_ok,t121606_ok,t121607_ok,t121608_ok]
  decide +kernel
def t84687 : CertTree := (.advance 3 5 t121604)
theorem t84687_ok : checkTreeNode 12 85 11 [1,4,0,2,9,8,0,0,6,7,3] [] [] t84687 = true := by
  dsimp only [t84687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121604_ok]
  decide +kernel
def t84686 : CertTree := (.conflictDup 6 8 8 11)
theorem t84686_ok : checkTreeNode 12 85 11 [1,4,0,2,0,9,10,7,6,8,3] [] [] t84686 = true := by
  decide +kernel
def t84685 : CertTree := (.conflictDup 3 6 7 10)
theorem t84685_ok : checkTreeNode 12 85 11 [1,4,0,2,10,9,0,7,6,8,3] [] [] t84685 = true := by
  decide +kernel
def t84684 : CertTree := (.conflictDup 0 4 8 11)
theorem t84684_ok : checkTreeNode 12 85 11 [1,4,10,2,0,9,0,7,6,8,3] [] [] t84684 = true := by
  decide +kernel
def t84683 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84683_ok : checkTreeNode 12 85 11 [1,4,0,2,0,9,0,7,6,8,3] [10] [] t84683 = true := by
  decide +kernel
def t84682 : CertTree := (.conflictDup 5 7 8 11)
theorem t84682_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,10,7,6,9,3] [] [] t84682 = true := by
  decide +kernel
def t84681 : CertTree := (.conflictDup 3 5 9 11)
theorem t84681_ok : checkTreeNode 12 85 11 [1,4,0,2,10,8,0,7,6,9,3] [] [] t84681 = true := by
  decide +kernel
def t84680 : CertTree := (.conflictDup 2 4 9 11)
theorem t84680_ok : checkTreeNode 12 85 11 [1,4,10,2,0,8,0,7,6,9,3] [] [] t84680 = true := by
  decide +kernel
def t84679 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84679_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,0,7,6,9,3] [10] [] t84679 = true := by
  decide +kernel
def t84678 : CertTree := (.conflictDup 7 9 9 11)
theorem t84678_ok : checkTreeNode 12 85 11 [1,4,0,2,9,8,0,7,6,10,3] [] [] t84678 = true := by
  decide +kernel
def t84677 : CertTree := (.conflictDup 4 6 6 8)
theorem t84677_ok : checkTreeNode 12 85 11 [1,4,0,2,9,8,10,7,6,0,3] [] [] t84677 = true := by
  decide +kernel
def t84676 : CertTree := (.conflictDup 0 4 4 6)
theorem t84676_ok : checkTreeNode 12 85 11 [1,4,10,2,9,8,0,7,6,0,3] [] [] t84676 = true := by
  decide +kernel
def t84675 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t84675_ok : checkTreeNode 12 85 11 [1,4,0,2,9,8,0,7,6,0,3] [10] [] t84675 = true := by
  decide +kernel
def t84674 : CertTree := (.branch false t121600 [(2,t121601),(5,t121602),(6,t121603)])
theorem t84674_ok : checkTreeNode 12 85 11 [1,4,0,2,8,0,0,7,6,9,3] [] [] t84674 = true := by
  dsimp only [t84674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121600_ok,t121601_ok,t121602_ok,t121603_ok]
  decide +kernel
def t84673 : CertTree := (.branch false t121596 [(2,t121597),(6,t121598),(9,t121599)])
theorem t84673_ok : checkTreeNode 12 85 11 [1,4,0,2,8,9,0,7,6,0,3] [] [] t84673 = true := by
  dsimp only [t84673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121596_ok,t121597_ok,t121598_ok,t121599_ok]
  decide +kernel
def t84672 : CertTree := (.conflictDup 6 8 8 11)
theorem t84672_ok : checkTreeNode 12 85 11 [1,4,0,2,0,9,7,10,6,8,3] [] [] t84672 = true := by
  decide +kernel
def t84671 : CertTree := (.advance 9 11 t121595)
theorem t84671_ok : checkTreeNode 12 85 11 [1,4,0,2,10,9,7,0,6,8,3] [] [] t84671 = true := by
  dsimp only [t84671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121595_ok]
  decide +kernel
def t84670 : CertTree := (.conflictDup 0 4 8 11)
theorem t84670_ok : checkTreeNode 12 85 11 [1,4,10,2,0,9,7,0,6,8,3] [] [] t84670 = true := by
  decide +kernel
def t84669 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84669_ok : checkTreeNode 12 85 11 [1,4,0,2,0,9,7,0,6,8,3] [10] [] t84669 = true := by
  decide +kernel
def t84668 : CertTree := (.conflictDup 3 6 8 11)
theorem t84668_ok : checkTreeNode 12 85 11 [1,4,0,2,9,8,7,0,6,10,3] [] [] t84668 = true := by
  decide +kernel
def t84667 : CertTree := (.conflictDup 4 6 6 8)
theorem t84667_ok : checkTreeNode 12 85 11 [1,4,0,2,9,8,7,10,6,0,3] [] [] t84667 = true := by
  decide +kernel
def t84666 : CertTree := (.conflictDup 0 3 5 7)
theorem t84666_ok : checkTreeNode 12 85 11 [1,4,10,2,9,8,7,0,6,0,3] [] [] t84666 = true := by
  decide +kernel
def t84665 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t84665_ok : checkTreeNode 12 85 11 [1,4,0,2,9,8,7,0,6,0,3] [10] [] t84665 = true := by
  decide +kernel
def t84664 : CertTree := (.branch false t121591 [(2,t121592),(5,t121593),(7,t121594)])
theorem t84664_ok : checkTreeNode 12 85 11 [1,4,0,2,8,0,7,0,6,9,3] [] [] t84664 = true := by
  dsimp only [t84664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121591_ok,t121592_ok,t121593_ok,t121594_ok]
  decide +kernel
def t84663 : CertTree := (.branch false t121587 [(2,t121588),(7,t121589),(9,t121590)])
theorem t84663_ok : checkTreeNode 12 85 11 [1,4,0,2,8,9,7,0,6,0,3] [] [] t84663 = true := by
  dsimp only [t84663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121587_ok,t121588_ok,t121589_ok,t121590_ok]
  decide +kernel
def t84662 : CertTree := (.conflictDup 5 7 8 11)
theorem t84662_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,10,9,6,8,3] [] [] t84662 = true := by
  decide +kernel
def t84661 : CertTree := (.conflictDup 4 6 8 11)
theorem t84661_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,0,9,6,8,3] [] [] t84661 = true := by
  decide +kernel
def t84660 : CertTree := (.conflictDup 0 4 8 11)
theorem t84660_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,0,9,6,8,3] [] [] t84660 = true := by
  decide +kernel
def t84659 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84659_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,0,9,6,8,3] [10] [] t84659 = true := by
  decide +kernel
def t84658 : CertTree := (.conflictDup 5 7 7 9)
theorem t84658_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,9,10,6,8,3] [] [] t84658 = true := by
  decide +kernel
def t84657 : CertTree := (.conflictDup 4 6 8 11)
theorem t84657_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,9,0,6,8,3] [] [] t84657 = true := by
  decide +kernel
def t84656 : CertTree := (.conflictDup 0 4 8 11)
theorem t84656_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,9,0,6,8,3] [] [] t84656 = true := by
  decide +kernel
def t84655 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84655_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,9,0,6,8,3] [10] [] t84655 = true := by
  decide +kernel
def t84654 : CertTree := (.conflictDup 6 8 8 11)
theorem t84654_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,10,8,6,9,3] [] [] t84654 = true := by
  decide +kernel
def t84653 : CertTree := (.conflictDup 3 5 9 11)
theorem t84653_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,0,8,6,9,3] [] [] t84653 = true := by
  decide +kernel
def t84652 : CertTree := (.conflictDup 2 4 9 11)
theorem t84652_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,0,8,6,9,3] [] [] t84652 = true := by
  decide +kernel
def t84651 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84651_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,0,8,6,9,3] [10] [] t84651 = true := by
  decide +kernel
def t84650 : CertTree := (.conflictDup 4 6 8 10)
theorem t84650_ok : checkTreeNode 12 85 11 [1,4,0,2,9,7,0,8,6,10,3] [] [] t84650 = true := by
  decide +kernel
def t84649 : CertTree := (.conflictDup 3 6 6 8)
theorem t84649_ok : checkTreeNode 12 85 11 [1,4,0,2,9,7,10,8,6,0,3] [] [] t84649 = true := by
  decide +kernel
def t84648 : CertTree := (.conflictDup 1 3 7 9)
theorem t84648_ok : checkTreeNode 12 85 11 [1,4,10,2,9,7,0,8,6,0,3] [] [] t84648 = true := by
  decide +kernel
def t84647 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t84647_ok : checkTreeNode 12 85 11 [1,4,0,2,9,7,0,8,6,0,3] [10] [] t84647 = true := by
  decide +kernel
def t84646 : CertTree := (.conflictDup 4 6 8 10)
theorem t84646_ok : checkTreeNode 12 85 11 [1,4,0,2,9,7,8,0,6,10,3] [] [] t84646 = true := by
  decide +kernel
def t84645 : CertTree := (.conflictDup 4 6 7 9)
theorem t84645_ok : checkTreeNode 12 85 11 [1,4,0,2,9,7,8,10,6,0,3] [] [] t84645 = true := by
  decide +kernel
def t84644 : CertTree := (.conflictDup 0 3 5 7)
theorem t84644_ok : checkTreeNode 12 85 11 [1,4,10,2,9,7,8,0,6,0,3] [] [] t84644 = true := by
  decide +kernel
def t84643 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t84643_ok : checkTreeNode 12 85 11 [1,4,0,2,9,7,8,0,6,0,3] [10] [] t84643 = true := by
  decide +kernel
def t84642 : CertTree := (.branch false t121583 [(2,t121584),(5,t121585),(6,t121586)])
theorem t84642_ok : checkTreeNode 12 85 11 [1,4,0,2,7,0,0,8,6,10,3] [] [] t84642 = true := by
  dsimp only [t84642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121583_ok,t121584_ok,t121585_ok,t121586_ok]
  decide +kernel
def t84641 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t84641_ok : checkTreeNode 12 85 11 [1,4,0,2,7,0,10,8,6,0,3] [] [] t84641 = true := by
  decide +kernel
def t84640 : CertTree := (.dual 33 [(2,p 0xb96a48b520b92730939441c834618830c2),(1,p 0xb96a48b520990730739439c82c518828c2)] [])
theorem t84640_ok : checkTreeNode 12 85 11 [1,4,0,2,7,10,0,8,6,0,3] [] [] t84640 = true := by
  decide +kernel
def t84639 : CertTree := (.conflictDup 1 3 7 9)
theorem t84639_ok : checkTreeNode 12 85 11 [1,4,10,2,7,0,0,8,6,0,3] [] [] t84639 = true := by
  decide +kernel
def t84638 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t84638_ok : checkTreeNode 12 85 11 [1,4,0,2,7,0,0,8,6,0,3] [10] [] t84638 = true := by
  decide +kernel
def t84637 : CertTree := (.branch false t121579 [(2,t121580),(5,t121581),(7,t121582)])
theorem t84637_ok : checkTreeNode 12 85 11 [1,4,0,2,7,0,8,0,6,10,3] [] [] t84637 = true := by
  dsimp only [t84637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121579_ok,t121580_ok,t121581_ok,t121582_ok]
  decide +kernel
def t84636 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t84636_ok : checkTreeNode 12 85 11 [1,4,0,2,7,0,8,10,6,0,3] [] [] t84636 = true := by
  decide +kernel
def t84635 : CertTree := (.dual 10003 [(526,p 0xb96a4972d07128308414420834518828c2),(527,p 0x2e5a925c941c420c2c518828c2)] [])
theorem t84635_ok : checkTreeNode 12 85 11 [1,4,0,2,7,10,8,0,6,0,3] [] [] t84635 = true := by
  decide +kernel
def t84634 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t84634_ok : checkTreeNode 12 85 11 [1,4,10,2,7,0,8,0,6,0,3] [] [] t84634 = true := by
  decide +kernel
def t84633 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t84633_ok : checkTreeNode 12 85 11 [1,4,0,2,7,0,8,0,6,0,3] [10] [] t84633 = true := by
  decide +kernel
def t84632 : CertTree := (.branch false t121575 [(2,t121576),(6,t121577),(7,t121578)])
theorem t84632_ok : checkTreeNode 12 85 11 [1,4,0,2,7,8,0,0,6,10,3] [] [] t84632 = true := by
  dsimp only [t84632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121575_ok,t121576_ok,t121577_ok,t121578_ok]
  decide +kernel
def t84631 : CertTree := (.dual 33 [(2,p 0xb96a48b520b92730939441c834618830c2),(1,p 0xb96a48b520990730739439c82c518828c2)] [])
theorem t84631_ok : checkTreeNode 12 85 11 [1,4,0,2,7,8,0,10,6,0,3] [] [] t84631 = true := by
  decide +kernel
def t84630 : CertTree := (.dual 13 [(1,p 0xb96a4972d0712830941442083c618830c2)] [])
theorem t84630_ok : checkTreeNode 12 85 11 [1,4,0,2,7,8,10,0,6,0,3] [] [] t84630 = true := by
  decide +kernel
def t84629 : CertTree := (.conflictDup 0 3 4 6)
theorem t84629_ok : checkTreeNode 12 85 11 [1,4,10,2,7,8,0,0,6,0,3] [] [] t84629 = true := by
  decide +kernel
def t84628 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t84628_ok : checkTreeNode 12 85 11 [1,4,0,2,7,8,0,0,6,0,3] [10] [] t84628 = true := by
  decide +kernel
def t48722 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x6962948)] [])
theorem t48722_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,9,8,6,7,3] [] [] t48722 = true := by
  decide +kernel
def t48721 : CertTree := (.advance 9 11 t84693)
theorem t48721_ok : checkTreeNode 12 85 10 [1,4,0,2,0,9,0,8,6,7,3] [] [] t48721 = true := by
  dsimp only [t48721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84693_ok]
  decide +kernel
def t48720 : CertTree := (.dual 25 [(1,p 0x1544631431882c418820c2),(1,p 0x153c6314318824418820c2),(2,p 0x113c6314318824418820c2),(8,p 0x1e318c)] [])
theorem t48720_ok : checkTreeNode 12 85 10 [1,4,0,2,9,0,0,8,6,7,3] [] [] t48720 = true := by
  decide +kernel
def t48719 : CertTree := (.conflictDup 0 4 8 11)
theorem t48719_ok : checkTreeNode 12 85 10 [1,4,9,2,0,0,0,8,6,7,3] [] [] t48719 = true := by
  decide +kernel
def t48718 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t48718_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,0,8,6,7,3] [9] [] t48718 = true := by
  decide +kernel
def t48717 : CertTree := (.advance 9 11 t84692)
theorem t48717_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,8,9,6,7,3] [] [] t48717 = true := by
  dsimp only [t48717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84692_ok]
  decide +kernel
def t48716 : CertTree := (.advance 9 11 t84691)
theorem t48716_ok : checkTreeNode 12 85 10 [1,4,0,2,0,9,8,0,6,7,3] [] [] t48716 = true := by
  dsimp only [t48716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84691_ok]
  decide +kernel
def t48715 : CertTree := (.advance 9 11 t84690)
theorem t48715_ok : checkTreeNode 12 85 10 [1,4,0,2,9,0,8,0,6,7,3] [] [] t48715 = true := by
  dsimp only [t48715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84690_ok]
  decide +kernel
def t48714 : CertTree := (.conflictDup 0 4 8 11)
theorem t48714_ok : checkTreeNode 12 85 10 [1,4,9,2,0,0,8,0,6,7,3] [] [] t48714 = true := by
  decide +kernel
def t48713 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48713_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,8,0,6,7,3] [9] [] t48713 = true := by
  decide +kernel
def t48712 : CertTree := (.advance 9 11 t84689)
theorem t48712_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,0,9,6,7,3] [] [] t48712 = true := by
  dsimp only [t48712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84689_ok]
  decide +kernel
def t48711 : CertTree := (.advance 9 11 t84688)
theorem t48711_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,9,0,6,7,3] [] [] t48711 = true := by
  dsimp only [t48711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84688_ok]
  decide +kernel
def t48710 : CertTree := (.advance 9 11 t84687)
theorem t48710_ok : checkTreeNode 12 85 10 [1,4,0,2,9,8,0,0,6,7,3] [] [] t48710 = true := by
  dsimp only [t48710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84687_ok]
  decide +kernel
def t48709 : CertTree := (.conflictDup 0 4 8 11)
theorem t48709_ok : checkTreeNode 12 85 10 [1,4,9,2,0,8,0,0,6,7,3] [] [] t48709 = true := by
  decide +kernel
def t48708 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48708_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,0,0,6,7,3] [9] [] t48708 = true := by
  decide +kernel
def t48707 : CertTree := (.dual 9999 [(435,p 0x9a239482c518828c2),(435,p 0x99e39482c418820c2),(434,p 0x89e31482c418820c2)] [])
theorem t48707_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,9,7,6,8,3] [] [] t48707 = true := by
  decide +kernel
def t48706 : CertTree := (.branch false t84683 [(2,t84684),(4,t84685),(6,t84686)])
theorem t48706_ok : checkTreeNode 12 85 10 [1,4,0,2,0,9,0,7,6,8,3] [] [] t48706 = true := by
  dsimp only [t48706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84683_ok,t84684_ok,t84685_ok,t84686_ok]
  decide +kernel
def t48705 : CertTree := (.conflictDup 3 5 9 11)
theorem t48705_ok : checkTreeNode 12 85 10 [1,4,0,2,9,0,0,7,6,8,3] [] [] t48705 = true := by
  decide +kernel
def t48704 : CertTree := (.conflictDup 2 4 9 11)
theorem t48704_ok : checkTreeNode 12 85 10 [1,4,9,2,0,0,0,7,6,8,3] [] [] t48704 = true := by
  decide +kernel
def t48703 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t48703_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,0,7,6,8,3] [9] [] t48703 = true := by
  decide +kernel
def t48702 : CertTree := (.branch false t84679 [(2,t84680),(4,t84681),(6,t84682)])
theorem t48702_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,0,7,6,9,3] [] [] t48702 = true := by
  dsimp only [t48702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84679_ok,t84680_ok,t84681_ok,t84682_ok]
  decide +kernel
def t48701 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48701_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,9,7,6,0,3] [] [] t48701 = true := by
  decide +kernel
def t48700 : CertTree := (.branch false t84675 [(2,t84676),(6,t84677),(9,t84678)])
theorem t48700_ok : checkTreeNode 12 85 10 [1,4,0,2,9,8,0,7,6,0,3] [] [] t48700 = true := by
  dsimp only [t48700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84675_ok,t84676_ok,t84677_ok,t84678_ok]
  decide +kernel
def t48699 : CertTree := (.conflictDup 1 3 7 9)
theorem t48699_ok : checkTreeNode 12 85 10 [1,4,9,2,0,8,0,7,6,0,3] [] [] t48699 = true := by
  decide +kernel
def t48698 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t48698_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,0,7,6,0,3] [9] [] t48698 = true := by
  decide +kernel
def t48697 : CertTree := (.advance 3 5 t84674)
theorem t48697_ok : checkTreeNode 12 85 10 [1,4,0,2,8,0,0,7,6,9,3] [] [] t48697 = true := by
  dsimp only [t48697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84674_ok]
  decide +kernel
def t48696 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t48696_ok : checkTreeNode 12 85 10 [1,4,0,2,8,0,9,7,6,0,3] [] [] t48696 = true := by
  decide +kernel
def t48695 : CertTree := (.advance 3 5 t84673)
theorem t48695_ok : checkTreeNode 12 85 10 [1,4,0,2,8,9,0,7,6,0,3] [] [] t48695 = true := by
  dsimp only [t48695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84673_ok]
  decide +kernel
def t48694 : CertTree := (.conflictDup 1 3 7 9)
theorem t48694_ok : checkTreeNode 12 85 10 [1,4,9,2,8,0,0,7,6,0,3] [] [] t48694 = true := by
  decide +kernel
def t48693 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t48693_ok : checkTreeNode 12 85 10 [1,4,0,2,8,0,0,7,6,0,3] [9] [] t48693 = true := by
  decide +kernel
def t48692 : CertTree := (.dual 9999 [(435,p 0x9a239482c518828c2),(435,p 0x99e39482c418820c2),(434,p 0x89e31482c418820c2)] [])
theorem t48692_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,7,9,6,8,3] [] [] t48692 = true := by
  decide +kernel
def t48691 : CertTree := (.branch false t84669 [(2,t84670),(4,t84671),(7,t84672)])
theorem t48691_ok : checkTreeNode 12 85 10 [1,4,0,2,0,9,7,0,6,8,3] [] [] t48691 = true := by
  dsimp only [t48691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84669_ok,t84670_ok,t84671_ok,t84672_ok]
  decide +kernel
def t48690 : CertTree := (.conflictDup 3 5 9 11)
theorem t48690_ok : checkTreeNode 12 85 10 [1,4,0,2,9,0,7,0,6,8,3] [] [] t48690 = true := by
  decide +kernel
def t48689 : CertTree := (.conflictDup 2 4 9 11)
theorem t48689_ok : checkTreeNode 12 85 10 [1,4,9,2,0,0,7,0,6,8,3] [] [] t48689 = true := by
  decide +kernel
def t48688 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48688_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,7,0,6,8,3] [9] [] t48688 = true := by
  decide +kernel
def t48687 : CertTree := (.conflictDup 5 7 8 10)
theorem t48687_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,7,0,6,9,3] [] [] t48687 = true := by
  decide +kernel
def t48686 : CertTree := (.conflictDup 5 7 7 9)
theorem t48686_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,7,9,6,0,3] [] [] t48686 = true := by
  decide +kernel
def t48685 : CertTree := (.branch false t84665 [(2,t84666),(7,t84667),(9,t84668)])
theorem t48685_ok : checkTreeNode 12 85 10 [1,4,0,2,9,8,7,0,6,0,3] [] [] t48685 = true := by
  dsimp only [t48685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84665_ok,t84666_ok,t84667_ok,t84668_ok]
  decide +kernel
def t48684 : CertTree := (.conflictDup 1 4 5 7)
theorem t48684_ok : checkTreeNode 12 85 10 [1,4,9,2,0,8,7,0,6,0,3] [] [] t48684 = true := by
  decide +kernel
def t48683 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48683_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,7,0,6,0,3] [9] [] t48683 = true := by
  decide +kernel
def t48682 : CertTree := (.advance 3 5 t84664)
theorem t48682_ok : checkTreeNode 12 85 10 [1,4,0,2,8,0,7,0,6,9,3] [] [] t48682 = true := by
  dsimp only [t48682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84664_ok]
  decide +kernel
def t48681 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t48681_ok : checkTreeNode 12 85 10 [1,4,0,2,8,0,7,9,6,0,3] [] [] t48681 = true := by
  decide +kernel
def t48680 : CertTree := (.advance 3 5 t84663)
theorem t48680_ok : checkTreeNode 12 85 10 [1,4,0,2,8,9,7,0,6,0,3] [] [] t48680 = true := by
  dsimp only [t48680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84663_ok]
  decide +kernel
def t48679 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t48679_ok : checkTreeNode 12 85 10 [1,4,9,2,8,0,7,0,6,0,3] [] [] t48679 = true := by
  decide +kernel
def t48678 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t48678_ok : checkTreeNode 12 85 10 [1,4,0,2,8,0,7,0,6,0,3] [9] [] t48678 = true := by
  decide +kernel
def t48677 : CertTree := (.branch false t84659 [(2,t84660),(4,t84661),(6,t84662)])
theorem t48677_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,0,9,6,8,3] [] [] t48677 = true := by
  dsimp only [t48677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84659_ok,t84660_ok,t84661_ok,t84662_ok]
  decide +kernel
def t48676 : CertTree := (.branch false t84655 [(2,t84656),(4,t84657),(7,t84658)])
theorem t48676_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,9,0,6,8,3] [] [] t48676 = true := by
  dsimp only [t48676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84655_ok,t84656_ok,t84657_ok,t84658_ok]
  decide +kernel
def t48675 : CertTree := (.conflictDup 3 5 9 11)
theorem t48675_ok : checkTreeNode 12 85 10 [1,4,0,2,9,7,0,0,6,8,3] [] [] t48675 = true := by
  decide +kernel
def t48674 : CertTree := (.conflictDup 2 4 9 11)
theorem t48674_ok : checkTreeNode 12 85 10 [1,4,9,2,0,7,0,0,6,8,3] [] [] t48674 = true := by
  decide +kernel
def t48673 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48673_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,0,0,6,8,3] [9] [] t48673 = true := by
  decide +kernel
def t48672 : CertTree := (.branch false t84651 [(2,t84652),(4,t84653),(6,t84654)])
theorem t48672_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,0,8,6,9,3] [] [] t48672 = true := by
  dsimp only [t48672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84651_ok,t84652_ok,t84653_ok,t84654_ok]
  decide +kernel
def t48671 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48671_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,9,8,6,0,3] [] [] t48671 = true := by
  decide +kernel
def t48670 : CertTree := (.branch false t84647 [(2,t84648),(6,t84649),(9,t84650)])
theorem t48670_ok : checkTreeNode 12 85 10 [1,4,0,2,9,7,0,8,6,0,3] [] [] t48670 = true := by
  dsimp only [t48670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84647_ok,t84648_ok,t84649_ok,t84650_ok]
  decide +kernel
def t48669 : CertTree := (.conflictDup 0 3 7 9)
theorem t48669_ok : checkTreeNode 12 85 10 [1,4,9,2,0,7,0,8,6,0,3] [] [] t48669 = true := by
  decide +kernel
def t48668 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t48668_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,0,8,6,0,3] [9] [] t48668 = true := by
  decide +kernel
def t48667 : CertTree := (.conflictDup 5 7 8 10)
theorem t48667_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,8,0,6,9,3] [] [] t48667 = true := by
  decide +kernel
def t48666 : CertTree := (.conflictDup 5 7 7 9)
theorem t48666_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,8,9,6,0,3] [] [] t48666 = true := by
  decide +kernel
def t48665 : CertTree := (.branch false t84643 [(2,t84644),(7,t84645),(9,t84646)])
theorem t48665_ok : checkTreeNode 12 85 10 [1,4,0,2,9,7,8,0,6,0,3] [] [] t48665 = true := by
  dsimp only [t48665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84643_ok,t84644_ok,t84645_ok,t84646_ok]
  decide +kernel
def t48664 : CertTree := (.conflictDup 1 4 5 7)
theorem t48664_ok : checkTreeNode 12 85 10 [1,4,9,2,0,7,8,0,6,0,3] [] [] t48664 = true := by
  decide +kernel
def t48663 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48663_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,8,0,6,0,3] [9] [] t48663 = true := by
  decide +kernel
def t48662 : CertTree := (.conflictDup 4 6 8 10)
theorem t48662_ok : checkTreeNode 12 85 10 [1,4,0,2,8,7,0,0,6,9,3] [] [] t48662 = true := by
  decide +kernel
def t48661 : CertTree := (.conflictDup 4 6 7 9)
theorem t48661_ok : checkTreeNode 12 85 10 [1,4,0,2,8,7,0,9,6,0,3] [] [] t48661 = true := by
  decide +kernel
def t48660 : CertTree := (.dual 4999 [(238,p 0xb96a4972d07128309414420834618830c2),(238,p 0x2e5a925c941c4a0c2c518828c2),(1667,p 0x5294)] [])
theorem t48660_ok : checkTreeNode 12 85 10 [1,4,0,2,8,7,9,0,6,0,3] [] [] t48660 = true := by
  decide +kernel
def t48659 : CertTree := (.conflictDup 1 4 4 6)
theorem t48659_ok : checkTreeNode 12 85 10 [1,4,9,2,8,7,0,0,6,0,3] [] [] t48659 = true := by
  decide +kernel
def t48658 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t48658_ok : checkTreeNode 12 85 10 [1,4,0,2,8,7,0,0,6,0,3] [9] [] t48658 = true := by
  decide +kernel
def t48657 : CertTree := (.branch false t84638 [(2,t84639),(5,t84640),(6,t84641),(9,t84642)])
theorem t48657_ok : checkTreeNode 12 85 10 [1,4,0,2,7,0,0,8,6,0,3] [] [] t48657 = true := by
  dsimp only [t48657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84638_ok,t84639_ok,t84640_ok,t84641_ok,t84642_ok]
  decide +kernel
def t48656 : CertTree := (.branch false t84633 [(2,t84634),(5,t84635),(7,t84636),(9,t84637)])
theorem t48656_ok : checkTreeNode 12 85 10 [1,4,0,2,7,0,8,0,6,0,3] [] [] t48656 = true := by
  dsimp only [t48656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84633_ok,t84634_ok,t84635_ok,t84636_ok,t84637_ok]
  decide +kernel
def t48655 : CertTree := (.branch false t84628 [(2,t84629),(6,t84630),(7,t84631),(9,t84632)])
theorem t48655_ok : checkTreeNode 12 85 10 [1,4,0,2,7,8,0,0,6,0,3] [] [] t48655 = true := by
  dsimp only [t48655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84628_ok,t84629_ok,t84630_ok,t84631_ok,t84632_ok]
  decide +kernel
def t25019 : CertTree := (.branch false t48718 [(2,t48719),(4,t48720),(5,t48721),(6,t48722)])
theorem t25019_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,0,8,6,7,3] [] [] t25019 = true := by
  dsimp only [t25019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48718_ok,t48719_ok,t48720_ok,t48721_ok,t48722_ok]
  decide +kernel
def t25018 : CertTree := (.branch false t48713 [(2,t48714),(4,t48715),(5,t48716),(7,t48717)])
theorem t25018_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,8,0,6,7,3] [] [] t25018 = true := by
  dsimp only [t25018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48713_ok,t48714_ok,t48715_ok,t48716_ok,t48717_ok]
  decide +kernel
def t25017 : CertTree := (.branch false t48708 [(2,t48709),(4,t48710),(6,t48711),(7,t48712)])
theorem t25017_ok : checkTreeNode 12 85 9 [1,4,0,2,0,8,0,0,6,7,3] [] [] t25017 = true := by
  dsimp only [t25017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48708_ok,t48709_ok,t48710_ok,t48711_ok,t48712_ok]
  decide +kernel
def t25016 : CertTree := (.conflictDup 3 5 9 11)
theorem t25016_ok : checkTreeNode 12 85 9 [1,4,0,2,8,0,0,0,6,7,3] [] [] t25016 = true := by
  decide +kernel
def t25015 : CertTree := (.conflictDup 2 4 9 11)
theorem t25015_ok : checkTreeNode 12 85 9 [1,4,8,2,0,0,0,0,6,7,3] [] [] t25015 = true := by
  decide +kernel
def t25014 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t25014_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,0,0,6,7,3] [8] [] t25014 = true := by
  decide +kernel
def t25013 : CertTree := (.branch false t48703 [(2,t48704),(4,t48705),(5,t48706),(6,t48707)])
theorem t25013_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,0,7,6,8,3] [] [] t25013 = true := by
  dsimp only [t25013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48703_ok,t48704_ok,t48705_ok,t48706_ok,t48707_ok]
  decide +kernel
def t25012 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t25012_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,8,7,6,0,3] [] [] t25012 = true := by
  decide +kernel
def t25011 : CertTree := (.branch false t48698 [(2,t48699),(4,t48700),(6,t48701),(9,t48702)])
theorem t25011_ok : checkTreeNode 12 85 9 [1,4,0,2,0,8,0,7,6,0,3] [] [] t25011 = true := by
  dsimp only [t25011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48698_ok,t48699_ok,t48700_ok,t48701_ok,t48702_ok]
  decide +kernel
def t25010 : CertTree := (.branch false t48693 [(2,t48694),(5,t48695),(6,t48696),(9,t48697)])
theorem t25010_ok : checkTreeNode 12 85 9 [1,4,0,2,8,0,0,7,6,0,3] [] [] t25010 = true := by
  dsimp only [t25010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48693_ok,t48694_ok,t48695_ok,t48696_ok,t48697_ok]
  decide +kernel
def t25009 : CertTree := (.conflictDup 0 3 7 9)
theorem t25009_ok : checkTreeNode 12 85 9 [1,4,8,2,0,0,0,7,6,0,3] [] [] t25009 = true := by
  decide +kernel
def t25008 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t25008_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,0,7,6,0,3] [8] [] t25008 = true := by
  decide +kernel
def t25007 : CertTree := (.branch false t48688 [(2,t48689),(4,t48690),(5,t48691),(7,t48692)])
theorem t25007_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,7,0,6,8,3] [] [] t25007 = true := by
  dsimp only [t25007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48688_ok,t48689_ok,t48690_ok,t48691_ok,t48692_ok]
  decide +kernel
def t25006 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t25006_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,7,8,6,0,3] [] [] t25006 = true := by
  decide +kernel
def t25005 : CertTree := (.branch false t48683 [(2,t48684),(4,t48685),(7,t48686),(9,t48687)])
theorem t25005_ok : checkTreeNode 12 85 9 [1,4,0,2,0,8,7,0,6,0,3] [] [] t25005 = true := by
  dsimp only [t25005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48683_ok,t48684_ok,t48685_ok,t48686_ok,t48687_ok]
  decide +kernel
def t25004 : CertTree := (.branch false t48678 [(2,t48679),(5,t48680),(7,t48681),(9,t48682)])
theorem t25004_ok : checkTreeNode 12 85 9 [1,4,0,2,8,0,7,0,6,0,3] [] [] t25004 = true := by
  dsimp only [t25004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48678_ok,t48679_ok,t48680_ok,t48681_ok,t48682_ok]
  decide +kernel
def t25003 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t25003_ok : checkTreeNode 12 85 9 [1,4,8,2,0,0,7,0,6,0,3] [] [] t25003 = true := by
  decide +kernel
def t25002 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t25002_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,7,0,6,0,3] [8] [] t25002 = true := by
  decide +kernel
def t25001 : CertTree := (.branch false t48673 [(2,t48674),(4,t48675),(6,t48676),(7,t48677)])
theorem t25001_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,0,0,6,8,3] [] [] t25001 = true := by
  dsimp only [t25001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48673_ok,t48674_ok,t48675_ok,t48676_ok,t48677_ok]
  decide +kernel
def t25000 : CertTree := (.branch false t48668 [(2,t48669),(4,t48670),(6,t48671),(9,t48672)])
theorem t25000_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,0,8,6,0,3] [] [] t25000 = true := by
  dsimp only [t25000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48668_ok,t48669_ok,t48670_ok,t48671_ok,t48672_ok]
  decide +kernel
def t24999 : CertTree := (.branch false t48663 [(2,t48664),(4,t48665),(7,t48666),(9,t48667)])
theorem t24999_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,8,0,6,0,3] [] [] t24999 = true := by
  dsimp only [t24999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48663_ok,t48664_ok,t48665_ok,t48666_ok,t48667_ok]
  decide +kernel
def t24998 : CertTree := (.branch false t48658 [(2,t48659),(6,t48660),(7,t48661),(9,t48662)])
theorem t24998_ok : checkTreeNode 12 85 9 [1,4,0,2,8,7,0,0,6,0,3] [] [] t24998 = true := by
  dsimp only [t24998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48658_ok,t48659_ok,t48660_ok,t48661_ok,t48662_ok]
  decide +kernel
def t24997 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t24997_ok : checkTreeNode 12 85 9 [1,4,8,2,0,7,0,0,6,0,3] [] [] t24997 = true := by
  decide +kernel
def t24996 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t24996_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,0,0,6,0,3] [8] [] t24996 = true := by
  decide +kernel
def t24995 : CertTree := (.dual 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] [])
theorem t24995_ok : checkTreeNode 12 85 9 [1,4,0,2,7,0,0,0,6,8,3] [] [] t24995 = true := by
  decide +kernel
def t24994 : CertTree := (.advance 3 5 t48657)
theorem t24994_ok : checkTreeNode 12 85 9 [1,4,0,2,7,0,0,8,6,0,3] [] [] t24994 = true := by
  dsimp only [t24994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48657_ok]
  decide +kernel
def t24993 : CertTree := (.advance 3 5 t48656)
theorem t24993_ok : checkTreeNode 12 85 9 [1,4,0,2,7,0,8,0,6,0,3] [] [] t24993 = true := by
  dsimp only [t24993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48656_ok]
  decide +kernel
def t24992 : CertTree := (.advance 3 5 t48655)
theorem t24992_ok : checkTreeNode 12 85 9 [1,4,0,2,7,8,0,0,6,0,3] [] [] t24992 = true := by
  dsimp only [t24992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48655_ok]
  decide +kernel
def t24991 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t24991_ok : checkTreeNode 12 85 9 [1,4,8,2,7,0,0,0,6,0,3] [] [] t24991 = true := by
  decide +kernel
def t24990 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t24990_ok : checkTreeNode 12 85 9 [1,4,0,2,7,0,0,0,6,0,3] [8] [] t24990 = true := by
  decide +kernel
def t12153 : CertTree := (.branch false t25014 [(2,t25015),(4,t25016),(5,t25017),(6,t25018),(7,t25019)])
theorem t12153_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,0,0,6,7,3] [] [] t12153 = true := by
  dsimp only [t12153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25014_ok,t25015_ok,t25016_ok,t25017_ok,t25018_ok,t25019_ok]
  decide +kernel
def t12152 : CertTree := (.branch false t25008 [(2,t25009),(4,t25010),(5,t25011),(6,t25012),(9,t25013)])
theorem t12152_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,0,7,6,0,3] [] [] t12152 = true := by
  dsimp only [t12152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25008_ok,t25009_ok,t25010_ok,t25011_ok,t25012_ok,t25013_ok]
  decide +kernel
def t12151 : CertTree := (.branch false t25002 [(2,t25003),(4,t25004),(5,t25005),(7,t25006),(9,t25007)])
theorem t12151_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,7,0,6,0,3] [] [] t12151 = true := by
  dsimp only [t12151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25002_ok,t25003_ok,t25004_ok,t25005_ok,t25006_ok,t25007_ok]
  decide +kernel
def t12150 : CertTree := (.branch false t24996 [(2,t24997),(4,t24998),(6,t24999),(7,t25000),(9,t25001)])
theorem t12150_ok : checkTreeNode 12 85 8 [1,4,0,2,0,7,0,0,6,0,3] [] [] t12150 = true := by
  dsimp only [t12150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24996_ok,t24997_ok,t24998_ok,t24999_ok,t25000_ok,t25001_ok]
  decide +kernel
def t12149 : CertTree := (.branch false t24990 [(2,t24991),(5,t24992),(6,t24993),(7,t24994),(9,t24995)])
theorem t12149_ok : checkTreeNode 12 85 8 [1,4,0,2,7,0,0,0,6,0,3] [] [] t12149 = true := by
  dsimp only [t12149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24990_ok,t24991_ok,t24992_ok,t24993_ok,t24994_ok,t24995_ok]
  decide +kernel
def t12148 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t12148_ok : checkTreeNode 12 85 8 [1,4,7,2,0,0,0,0,6,0,3] [] [] t12148 = true := by
  decide +kernel
def t12147 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t12147_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,0,0,6,0,3] [7] [] t12147 = true := by
  decide +kernel
def t5107 : CertTree := (.branch false t12147 [(2,t12148),(4,t12149),(5,t12150),(6,t12151),(7,t12152),(9,t12153)])
theorem t5107_ok : checkTreeNode 12 85 7 [1,4,0,2,0,0,0,0,6,0,3] [] [] t5107 = true := by
  dsimp only [t5107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12147_ok,t12148_ok,t12149_ok,t12150_ok,t12151_ok,t12152_ok,t12153_ok]
  decide +kernel
end Pure12L85
