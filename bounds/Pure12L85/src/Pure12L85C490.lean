import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208360 : CertTree := (.conflictDup 2 4 7 9)
theorem t208360_ok : checkTreeNode 12 85 16 [1,4,15,2,12,8,11,10,7,6,3] [] [] t208360 = true := by
  decide +kernel
def t208359 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208359_ok : checkTreeNode 12 85 16 [1,4,0,2,12,8,11,10,7,6,3] [15] [] t208359 = true := by
  decide +kernel
def t208358 : CertTree := (.conflictDup 2 5 7 10)
theorem t208358_ok : checkTreeNode 12 85 16 [1,4,15,2,10,8,11,14,7,6,3] [] [] t208358 = true := by
  decide +kernel
def t208357 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208357_ok : checkTreeNode 12 85 16 [1,4,0,2,10,8,11,14,7,6,3] [15] [] t208357 = true := by
  decide +kernel
def t202022 : CertTree := (.conflictDup 4 6 7 10)
theorem t202022_ok : checkTreeNode 12 85 15 [1,4,0,2,10,14,8,11,7,6,3] [] [] t202022 = true := by
  decide +kernel
def t202021 : CertTree := (.conflictDup 2 4 8 11)
theorem t202021_ok : checkTreeNode 12 85 15 [1,4,14,2,10,0,8,11,7,6,3] [] [] t202021 = true := by
  decide +kernel
def t202020 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202020_ok : checkTreeNode 12 85 15 [1,4,0,2,10,0,8,11,7,6,3] [14] [] t202020 = true := by
  decide +kernel
def t202019 : CertTree := (.conflictDup 4 6 7 9)
theorem t202019_ok : checkTreeNode 12 85 15 [1,4,0,2,10,11,8,14,7,6,3] [] [] t202019 = true := by
  decide +kernel
def t202018 : CertTree := (.conflictDup 2 4 8 11)
theorem t202018_ok : checkTreeNode 12 85 15 [1,4,14,2,10,11,8,0,7,6,3] [] [] t202018 = true := by
  decide +kernel
def t202017 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202017_ok : checkTreeNode 12 85 15 [1,4,0,2,10,11,8,0,7,6,3] [14] [] t202017 = true := by
  decide +kernel
def t202016 : CertTree := (.branch false t208359 [(2,t208360)])
theorem t202016_ok : checkTreeNode 12 85 15 [1,4,0,2,12,8,11,10,7,6,3] [] [] t202016 = true := by
  dsimp only [t202016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208359_ok,t208360_ok]
  decide +kernel
def t202015 : CertTree := (.branch false t208357 [(2,t208358)])
theorem t202015_ok : checkTreeNode 12 85 15 [1,4,0,2,10,8,11,14,7,6,3] [] [] t202015 = true := by
  dsimp only [t202015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208357_ok,t208358_ok]
  decide +kernel
def t202014 : CertTree := (.conflictDup 2 4 8 11)
theorem t202014_ok : checkTreeNode 12 85 15 [1,4,14,2,10,8,11,0,7,6,3] [] [] t202014 = true := by
  decide +kernel
def t202013 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202013_ok : checkTreeNode 12 85 15 [1,4,0,2,10,8,11,0,7,6,3] [14] [] t202013 = true := by
  decide +kernel
def t202012 : CertTree := (.conflictDup 1 4 8 11)
theorem t202012_ok : checkTreeNode 12 85 15 [1,4,14,2,10,13,8,7,11,6,3] [] [] t202012 = true := by
  decide +kernel
def t202011 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t202011_ok : checkTreeNode 12 85 15 [1,4,0,2,10,13,8,7,11,6,3] [14] [] t202011 = true := by
  decide +kernel
def t202010 : CertTree := (.conflictDup 1 4 8 11)
theorem t202010_ok : checkTreeNode 12 85 15 [1,4,14,2,8,13,12,7,11,6,3] [] [] t202010 = true := by
  decide +kernel
def t202009 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t202009_ok : checkTreeNode 12 85 15 [1,4,0,2,8,13,12,7,11,6,3] [14] [] t202009 = true := by
  decide +kernel
def t187658 : CertTree := (.branch false t202020 [(2,t202021),(5,t202022)])
theorem t187658_ok : checkTreeNode 12 85 14 [1,4,0,2,10,0,8,11,7,6,3] [] [] t187658 = true := by
  dsimp only [t187658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202020_ok,t202021_ok,t202022_ok]
  decide +kernel
def t187657 : CertTree := (.branch false t202017 [(2,t202018),(7,t202019)])
theorem t187657_ok : checkTreeNode 12 85 14 [1,4,0,2,10,11,8,0,7,6,3] [] [] t187657 = true := by
  dsimp only [t187657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202017_ok,t202018_ok,t202019_ok]
  decide +kernel
def t187656 : CertTree := (.advance 3 5 t202016)
theorem t187656_ok : checkTreeNode 12 85 14 [1,4,0,2,12,8,11,10,7,6,3] [] [] t187656 = true := by
  dsimp only [t187656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202016_ok]
  decide +kernel
def t187655 : CertTree := (.branch false t202013 [(2,t202014),(7,t202015)])
theorem t187655_ok : checkTreeNode 12 85 14 [1,4,0,2,10,8,11,0,7,6,3] [] [] t187655 = true := by
  dsimp only [t187655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202013_ok,t202014_ok,t202015_ok]
  decide +kernel
def t187654 : CertTree := (.conflictDup 5 7 7 11)
theorem t187654_ok : checkTreeNode 12 85 14 [1,4,0,2,10,13,11,7,8,6,3] [] [] t187654 = true := by
  decide +kernel
def t187653 : CertTree := (.conflictDup 1 3 8 11)
theorem t187653_ok : checkTreeNode 12 85 14 [1,4,13,2,10,0,11,7,8,6,3] [] [] t187653 = true := by
  decide +kernel
def t187652 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187652_ok : checkTreeNode 12 85 14 [1,4,0,2,10,0,11,7,8,6,3] [13] [] t187652 = true := by
  decide +kernel
def t187651 : CertTree := (.branch false t202011 [(2,t202012)])
theorem t187651_ok : checkTreeNode 12 85 14 [1,4,0,2,10,13,8,7,11,6,3] [] [] t187651 = true := by
  dsimp only [t187651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202011_ok,t202012_ok]
  decide +kernel
def t187650 : CertTree := (.conflictDup 0 4 8 11)
theorem t187650_ok : checkTreeNode 12 85 14 [1,4,13,2,10,0,8,7,11,6,3] [] [] t187650 = true := by
  decide +kernel
def t187649 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187649_ok : checkTreeNode 12 85 14 [1,4,0,2,10,0,8,7,11,6,3] [13] [] t187649 = true := by
  decide +kernel
def t187648 : CertTree := (.conflictDup 5 7 8 10)
theorem t187648_ok : checkTreeNode 12 85 14 [1,4,0,2,10,11,8,7,13,6,3] [] [] t187648 = true := by
  decide +kernel
def t187647 : CertTree := (.conflictDup 2 4 6 8)
theorem t187647_ok : checkTreeNode 12 85 14 [1,4,13,2,10,11,8,7,0,6,3] [] [] t187647 = true := by
  decide +kernel
def t187646 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187646_ok : checkTreeNode 12 85 14 [1,4,0,2,10,11,8,7,0,6,3] [13] [] t187646 = true := by
  decide +kernel
def t187645 : CertTree := (.branch false t202009 [(2,t202010)])
theorem t187645_ok : checkTreeNode 12 85 14 [1,4,0,2,8,13,12,7,11,6,3] [] [] t187645 = true := by
  dsimp only [t187645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202009_ok,t202010_ok]
  decide +kernel
def t187644 : CertTree := (.conflictDup 0 4 8 11)
theorem t187644_ok : checkTreeNode 12 85 14 [1,4,13,2,8,0,12,7,11,6,3] [] [] t187644 = true := by
  decide +kernel
def t187643 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187643_ok : checkTreeNode 12 85 14 [1,4,0,2,8,0,12,7,11,6,3] [13] [] t187643 = true := by
  decide +kernel
def t187642 : CertTree := (.conflictDup 3 6 8 11)
theorem t187642_ok : checkTreeNode 12 85 14 [1,4,0,2,8,12,11,7,13,6,3] [] [] t187642 = true := by
  decide +kernel
def t187641 : CertTree := (.conflictDup 0 3 6 8)
theorem t187641_ok : checkTreeNode 12 85 14 [1,4,13,2,8,12,11,7,0,6,3] [] [] t187641 = true := by
  decide +kernel
def t187640 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187640_ok : checkTreeNode 12 85 14 [1,4,0,2,8,12,11,7,0,6,3] [13] [] t187640 = true := by
  decide +kernel
def t187639 : CertTree := (.conflictDup 3 6 7 10)
theorem t187639_ok : checkTreeNode 12 85 14 [1,4,0,2,10,13,7,11,8,6,3] [] [] t187639 = true := by
  decide +kernel
def t187638 : CertTree := (.conflictDup 1 3 8 11)
theorem t187638_ok : checkTreeNode 12 85 14 [1,4,13,2,10,0,7,11,8,6,3] [] [] t187638 = true := by
  decide +kernel
def t187637 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187637_ok : checkTreeNode 12 85 14 [1,4,0,2,10,0,7,11,8,6,3] [13] [] t187637 = true := by
  decide +kernel
def t187636 : CertTree := (.conflictDup 3 7 7 11)
theorem t187636_ok : checkTreeNode 12 85 14 [1,4,0,2,10,11,7,13,8,6,3] [] [] t187636 = true := by
  decide +kernel
def t187635 : CertTree := (.conflictDup 1 3 8 11)
theorem t187635_ok : checkTreeNode 12 85 14 [1,4,13,2,10,11,7,0,8,6,3] [] [] t187635 = true := by
  decide +kernel
def t187634 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187634_ok : checkTreeNode 12 85 14 [1,4,0,2,10,11,7,0,8,6,3] [13] [] t187634 = true := by
  decide +kernel
def t187633 : CertTree := (.conflictDup 5 7 8 11)
theorem t187633_ok : checkTreeNode 12 85 14 [1,4,0,2,10,13,7,8,11,6,3] [] [] t187633 = true := by
  decide +kernel
def t187632 : CertTree := (.conflictDup 0 4 8 11)
theorem t187632_ok : checkTreeNode 12 85 14 [1,4,13,2,10,0,7,8,11,6,3] [] [] t187632 = true := by
  decide +kernel
def t187631 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187631_ok : checkTreeNode 12 85 14 [1,4,0,2,10,0,7,8,11,6,3] [13] [] t187631 = true := by
  decide +kernel
def t187630 : CertTree := (.conflictDup 3 7 7 11)
theorem t187630_ok : checkTreeNode 12 85 14 [1,4,0,2,10,11,7,8,13,6,3] [] [] t187630 = true := by
  decide +kernel
def t187629 : CertTree := (.conflictDup 2 4 6 8)
theorem t187629_ok : checkTreeNode 12 85 14 [1,4,13,2,10,11,7,8,0,6,3] [] [] t187629 = true := by
  decide +kernel
def t187628 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187628_ok : checkTreeNode 12 85 14 [1,4,0,2,10,11,7,8,0,6,3] [13] [] t187628 = true := by
  decide +kernel
def t187627 : CertTree := (.conflictDup 5 7 8 11)
theorem t187627_ok : checkTreeNode 12 85 14 [1,4,0,2,8,13,7,12,11,6,3] [] [] t187627 = true := by
  decide +kernel
def t187626 : CertTree := (.conflictDup 0 4 8 11)
theorem t187626_ok : checkTreeNode 12 85 14 [1,4,13,2,8,0,7,12,11,6,3] [] [] t187626 = true := by
  decide +kernel
def t187625 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187625_ok : checkTreeNode 12 85 14 [1,4,0,2,8,0,7,12,11,6,3] [13] [] t187625 = true := by
  decide +kernel
def t187624 : CertTree := (.conflictDup 3 6 8 11)
theorem t187624_ok : checkTreeNode 12 85 14 [1,4,0,2,8,12,7,11,13,6,3] [] [] t187624 = true := by
  decide +kernel
def t187623 : CertTree := (.conflictDup 0 3 6 8)
theorem t187623_ok : checkTreeNode 12 85 14 [1,4,13,2,8,12,7,11,0,6,3] [] [] t187623 = true := by
  decide +kernel
def t187622 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187622_ok : checkTreeNode 12 85 14 [1,4,0,2,8,12,7,11,0,6,3] [13] [] t187622 = true := by
  decide +kernel
def t160218 : CertTree := (.conflictDup 4 6 7 10)
theorem t160218_ok : checkTreeNode 12 85 13 [1,4,0,2,12,11,8,10,7,6,3] [] [] t160218 = true := by
  decide +kernel
def t160217 : CertTree := (.conflictDup 1 3 8 11)
theorem t160217_ok : checkTreeNode 12 85 13 [1,4,12,2,0,11,8,10,7,6,3] [] [] t160217 = true := by
  decide +kernel
def t160216 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160216_ok : checkTreeNode 12 85 13 [1,4,0,2,0,11,8,10,7,6,3] [12] [] t160216 = true := by
  decide +kernel
def t160215 : CertTree := (.advance 8 10 t187658)
theorem t160215_ok : checkTreeNode 12 85 13 [1,4,0,2,10,0,8,11,7,6,3] [] [] t160215 = true := by
  dsimp only [t160215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187658_ok]
  decide +kernel
def t160214 : CertTree := (.advance 8 10 t187657)
theorem t160214_ok : checkTreeNode 12 85 13 [1,4,0,2,10,11,8,0,7,6,3] [] [] t160214 = true := by
  dsimp only [t160214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187657_ok]
  decide +kernel
def t160213 : CertTree := (.advance 8 10 t187656)
theorem t160213_ok : checkTreeNode 12 85 13 [1,4,0,2,12,8,11,10,7,6,3] [] [] t160213 = true := by
  dsimp only [t160213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187656_ok]
  decide +kernel
def t160212 : CertTree := (.conflictDup 1 3 8 11)
theorem t160212_ok : checkTreeNode 12 85 13 [1,4,12,2,0,8,11,10,7,6,3] [] [] t160212 = true := by
  decide +kernel
def t160211 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160211_ok : checkTreeNode 12 85 13 [1,4,0,2,0,8,11,10,7,6,3] [12] [] t160211 = true := by
  decide +kernel
def t160210 : CertTree := (.advance 8 10 t187655)
theorem t160210_ok : checkTreeNode 12 85 13 [1,4,0,2,10,8,11,0,7,6,3] [] [] t160210 = true := by
  dsimp only [t160210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187655_ok]
  decide +kernel
def t160209 : CertTree := (.branch false t187652 [(2,t187653),(5,t187654)])
theorem t160209_ok : checkTreeNode 12 85 13 [1,4,0,2,10,0,11,7,8,6,3] [] [] t160209 = true := by
  dsimp only [t160209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187652_ok,t187653_ok,t187654_ok]
  decide +kernel
def t160208 : CertTree := (.conflictDup 4 6 7 10)
theorem t160208_ok : checkTreeNode 12 85 13 [1,4,0,2,11,12,8,7,10,6,3] [] [] t160208 = true := by
  decide +kernel
def t160207 : CertTree := (.conflictDup 0 4 8 11)
theorem t160207_ok : checkTreeNode 12 85 13 [1,4,12,2,11,0,8,7,10,6,3] [] [] t160207 = true := by
  decide +kernel
def t160206 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t160206_ok : checkTreeNode 12 85 13 [1,4,0,2,11,0,8,7,10,6,3] [12] [] t160206 = true := by
  decide +kernel
def t160205 : CertTree := (.conflictDup 4 6 8 11)
theorem t160205_ok : checkTreeNode 12 85 13 [1,4,0,2,11,10,8,7,12,6,3] [] [] t160205 = true := by
  decide +kernel
def t160204 : CertTree := (.conflictDup 2 5 5 8)
theorem t160204_ok : checkTreeNode 12 85 13 [1,4,12,2,11,10,8,7,0,6,3] [] [] t160204 = true := by
  decide +kernel
def t160203 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160203_ok : checkTreeNode 12 85 13 [1,4,0,2,11,10,8,7,0,6,3] [12] [] t160203 = true := by
  decide +kernel
def t160202 : CertTree := (.branch false t187649 [(2,t187650),(5,t187651)])
theorem t160202_ok : checkTreeNode 12 85 13 [1,4,0,2,10,0,8,7,11,6,3] [] [] t160202 = true := by
  dsimp only [t160202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187649_ok,t187650_ok,t187651_ok]
  decide +kernel
def t160201 : CertTree := (.branch false t187646 [(2,t187647),(8,t187648)])
theorem t160201_ok : checkTreeNode 12 85 13 [1,4,0,2,10,11,8,7,0,6,3] [] [] t160201 = true := by
  dsimp only [t160201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187646_ok,t187647_ok,t187648_ok]
  decide +kernel
def t160200 : CertTree := (.conflictDup 3 6 8 11)
theorem t160200_ok : checkTreeNode 12 85 13 [1,4,0,2,11,8,10,7,12,6,3] [] [] t160200 = true := by
  decide +kernel
def t160199 : CertTree := (.conflictDup 0 3 6 8)
theorem t160199_ok : checkTreeNode 12 85 13 [1,4,12,2,11,8,10,7,0,6,3] [] [] t160199 = true := by
  decide +kernel
def t160198 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160198_ok : checkTreeNode 12 85 13 [1,4,0,2,11,8,10,7,0,6,3] [12] [] t160198 = true := by
  decide +kernel
def t160197 : CertTree := (.branch false t187643 [(2,t187644),(5,t187645)])
theorem t160197_ok : checkTreeNode 12 85 13 [1,4,0,2,8,0,12,7,11,6,3] [] [] t160197 = true := by
  dsimp only [t160197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187643_ok,t187644_ok,t187645_ok]
  decide +kernel
def t160196 : CertTree := (.conflictDup 4 6 8 11)
theorem t160196_ok : checkTreeNode 12 85 13 [1,4,0,2,8,12,0,7,11,6,3] [] [] t160196 = true := by
  decide +kernel
def t160195 : CertTree := (.conflictDup 0 3 8 10)
theorem t160195_ok : checkTreeNode 12 85 13 [1,4,12,2,8,0,0,7,11,6,3] [] [] t160195 = true := by
  decide +kernel
def t160194 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t160194_ok : checkTreeNode 12 85 13 [1,4,0,2,8,0,0,7,11,6,3] [12] [] t160194 = true := by
  decide +kernel
def t160193 : CertTree := (.conflictDup 6 8 8 10)
theorem t160193_ok : checkTreeNode 12 85 13 [1,4,0,2,8,0,11,7,12,6,3] [] [] t160193 = true := by
  decide +kernel
def t160192 : CertTree := (.branch false t187640 [(2,t187641),(8,t187642)])
theorem t160192_ok : checkTreeNode 12 85 13 [1,4,0,2,8,12,11,7,0,6,3] [] [] t160192 = true := by
  dsimp only [t160192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187640_ok,t187641_ok,t187642_ok]
  decide +kernel
def t160191 : CertTree := (.conflictDup 1 4 6 8)
theorem t160191_ok : checkTreeNode 12 85 13 [1,4,12,2,8,0,11,7,0,6,3] [] [] t160191 = true := by
  decide +kernel
def t160190 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t160190_ok : checkTreeNode 12 85 13 [1,4,0,2,8,0,11,7,0,6,3] [12] [] t160190 = true := by
  decide +kernel
def t160189 : CertTree := (.conflictDup 3 6 8 11)
theorem t160189_ok : checkTreeNode 12 85 13 [1,4,0,2,8,11,0,7,12,6,3] [] [] t160189 = true := by
  decide +kernel
def t160188 : CertTree := (.conflictDup 4 6 6 8)
theorem t160188_ok : checkTreeNode 12 85 13 [1,4,0,2,8,11,12,7,0,6,3] [] [] t160188 = true := by
  decide +kernel
def t160187 : CertTree := (.conflictDup 0 4 4 6)
theorem t160187_ok : checkTreeNode 12 85 13 [1,4,12,2,8,11,0,7,0,6,3] [] [] t160187 = true := by
  decide +kernel
def t160186 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160186_ok : checkTreeNode 12 85 13 [1,4,0,2,8,11,0,7,0,6,3] [12] [] t160186 = true := by
  decide +kernel
def t160185 : CertTree := (.branch false t187637 [(2,t187638),(5,t187639)])
theorem t160185_ok : checkTreeNode 12 85 13 [1,4,0,2,10,0,7,11,8,6,3] [] [] t160185 = true := by
  dsimp only [t160185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187637_ok,t187638_ok,t187639_ok]
  decide +kernel
def t160184 : CertTree := (.branch false t187634 [(2,t187635),(7,t187636)])
theorem t160184_ok : checkTreeNode 12 85 13 [1,4,0,2,10,11,7,0,8,6,3] [] [] t160184 = true := by
  dsimp only [t160184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187634_ok,t187635_ok,t187636_ok]
  decide +kernel
def t160183 : CertTree := (.conflictDup 5 7 8 11)
theorem t160183_ok : checkTreeNode 12 85 13 [1,4,0,2,11,12,7,8,10,6,3] [] [] t160183 = true := by
  decide +kernel
def t160182 : CertTree := (.conflictDup 0 4 8 11)
theorem t160182_ok : checkTreeNode 12 85 13 [1,4,12,2,11,0,7,8,10,6,3] [] [] t160182 = true := by
  decide +kernel
def t160181 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t160181_ok : checkTreeNode 12 85 13 [1,4,0,2,11,0,7,8,10,6,3] [12] [] t160181 = true := by
  decide +kernel
def t160180 : CertTree := (.conflictDup 4 6 8 11)
theorem t160180_ok : checkTreeNode 12 85 13 [1,4,0,2,11,10,7,8,12,6,3] [] [] t160180 = true := by
  decide +kernel
def t160179 : CertTree := (.conflictDup 2 5 5 8)
theorem t160179_ok : checkTreeNode 12 85 13 [1,4,12,2,11,10,7,8,0,6,3] [] [] t160179 = true := by
  decide +kernel
def t160178 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160178_ok : checkTreeNode 12 85 13 [1,4,0,2,11,10,7,8,0,6,3] [12] [] t160178 = true := by
  decide +kernel
def t160177 : CertTree := (.branch false t187631 [(2,t187632),(5,t187633)])
theorem t160177_ok : checkTreeNode 12 85 13 [1,4,0,2,10,0,7,8,11,6,3] [] [] t160177 = true := by
  dsimp only [t160177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187631_ok,t187632_ok,t187633_ok]
  decide +kernel
def t160176 : CertTree := (.branch false t187628 [(2,t187629),(8,t187630)])
theorem t160176_ok : checkTreeNode 12 85 13 [1,4,0,2,10,11,7,8,0,6,3] [] [] t160176 = true := by
  dsimp only [t160176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187628_ok,t187629_ok,t187630_ok]
  decide +kernel
def t160175 : CertTree := (.conflictDup 4 7 7 10)
theorem t160175_ok : checkTreeNode 12 85 13 [1,4,0,2,12,8,7,11,10,6,3] [] [] t160175 = true := by
  decide +kernel
def t160174 : CertTree := (.conflictDup 0 4 8 11)
theorem t160174_ok : checkTreeNode 12 85 13 [1,4,12,2,0,8,7,11,10,6,3] [] [] t160174 = true := by
  decide +kernel
def t160173 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160173_ok : checkTreeNode 12 85 13 [1,4,0,2,0,8,7,11,10,6,3] [12] [] t160173 = true := by
  decide +kernel
def t160172 : CertTree := (.conflictDup 3 6 8 11)
theorem t160172_ok : checkTreeNode 12 85 13 [1,4,0,2,11,8,7,10,12,6,3] [] [] t160172 = true := by
  decide +kernel
def t160171 : CertTree := (.conflictDup 0 3 6 8)
theorem t160171_ok : checkTreeNode 12 85 13 [1,4,12,2,11,8,7,10,0,6,3] [] [] t160171 = true := by
  decide +kernel
def t160170 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160170_ok : checkTreeNode 12 85 13 [1,4,0,2,11,8,7,10,0,6,3] [12] [] t160170 = true := by
  decide +kernel
def t160169 : CertTree := (.branch false t187625 [(2,t187626),(5,t187627)])
theorem t160169_ok : checkTreeNode 12 85 13 [1,4,0,2,8,0,7,12,11,6,3] [] [] t160169 = true := by
  dsimp only [t160169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187625_ok,t187626_ok,t187627_ok]
  decide +kernel
def t160168 : CertTree := (.conflictDup 4 6 8 11)
theorem t160168_ok : checkTreeNode 12 85 13 [1,4,0,2,8,12,7,0,11,6,3] [] [] t160168 = true := by
  decide +kernel
def t160167 : CertTree := (.conflictDup 0 3 8 10)
theorem t160167_ok : checkTreeNode 12 85 13 [1,4,12,2,8,0,7,0,11,6,3] [] [] t160167 = true := by
  decide +kernel
def t160166 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160166_ok : checkTreeNode 12 85 13 [1,4,0,2,8,0,7,0,11,6,3] [12] [] t160166 = true := by
  decide +kernel
def t160165 : CertTree := (.conflictDup 6 8 8 10)
theorem t160165_ok : checkTreeNode 12 85 13 [1,4,0,2,8,0,7,11,12,6,3] [] [] t160165 = true := by
  decide +kernel
def t160164 : CertTree := (.branch false t187622 [(2,t187623),(8,t187624)])
theorem t160164_ok : checkTreeNode 12 85 13 [1,4,0,2,8,12,7,11,0,6,3] [] [] t160164 = true := by
  dsimp only [t160164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187622_ok,t187623_ok,t187624_ok]
  decide +kernel
def t160163 : CertTree := (.conflictDup 1 4 6 8)
theorem t160163_ok : checkTreeNode 12 85 13 [1,4,12,2,8,0,7,11,0,6,3] [] [] t160163 = true := by
  decide +kernel
def t160162 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t160162_ok : checkTreeNode 12 85 13 [1,4,0,2,8,0,7,11,0,6,3] [12] [] t160162 = true := by
  decide +kernel
def t160161 : CertTree := (.conflictDup 3 6 8 11)
theorem t160161_ok : checkTreeNode 12 85 13 [1,4,0,2,8,11,7,0,12,6,3] [] [] t160161 = true := by
  decide +kernel
def t160160 : CertTree := (.conflictDup 4 6 6 8)
theorem t160160_ok : checkTreeNode 12 85 13 [1,4,0,2,8,11,7,12,0,6,3] [] [] t160160 = true := by
  decide +kernel
def t160159 : CertTree := (.conflictDup 1 4 5 7)
theorem t160159_ok : checkTreeNode 12 85 13 [1,4,12,2,8,11,7,0,0,6,3] [] [] t160159 = true := by
  decide +kernel
def t160158 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t160158_ok : checkTreeNode 12 85 13 [1,4,0,2,8,11,7,0,0,6,3] [12] [] t160158 = true := by
  decide +kernel
def t160157 : CertTree := (.conflictDup 3 7 7 10)
theorem t160157_ok : checkTreeNode 12 85 13 [1,4,0,2,11,7,8,12,10,6,3] [] [] t160157 = true := by
  decide +kernel
def t160156 : CertTree := (.conflictDup 0 4 8 11)
theorem t160156_ok : checkTreeNode 12 85 13 [1,4,12,2,11,7,8,0,10,6,3] [] [] t160156 = true := by
  decide +kernel
def t160155 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t160155_ok : checkTreeNode 12 85 13 [1,4,0,2,11,7,8,0,10,6,3] [12] [] t160155 = true := by
  decide +kernel
def t160154 : CertTree := (.conflictDup 4 7 7 10)
theorem t160154_ok : checkTreeNode 12 85 13 [1,4,0,2,12,7,8,10,11,6,3] [] [] t160154 = true := by
  decide +kernel
def t160153 : CertTree := (.conflictDup 0 3 8 10)
theorem t160153_ok : checkTreeNode 12 85 13 [1,4,12,2,0,7,8,10,11,6,3] [] [] t160153 = true := by
  decide +kernel
def t160152 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160152_ok : checkTreeNode 12 85 13 [1,4,0,2,0,7,8,10,11,6,3] [12] [] t160152 = true := by
  decide +kernel
def t121755 : CertTree := (.conflictDup 5 7 7 10)
theorem t121755_ok : checkTreeNode 12 85 12 [1,4,0,2,0,11,10,8,7,6,3] [] [] t121755 = true := by
  decide +kernel
def t121754 : CertTree := (.conflictDup 3 5 8 10)
theorem t121754_ok : checkTreeNode 12 85 12 [1,4,0,2,11,0,10,8,7,6,3] [] [] t121754 = true := by
  decide +kernel
def t121753 : CertTree := (.conflictDup 0 3 8 11)
theorem t121753_ok : checkTreeNode 12 85 12 [1,4,11,2,0,0,10,8,7,6,3] [] [] t121753 = true := by
  decide +kernel
def t121752 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121752_ok : checkTreeNode 12 85 12 [1,4,0,2,0,0,10,8,7,6,3] [11] [] t121752 = true := by
  decide +kernel
def t121751 : CertTree := (.conflictDup 5 7 7 10)
theorem t121751_ok : checkTreeNode 12 85 12 [1,4,0,2,0,10,11,8,7,6,3] [] [] t121751 = true := by
  decide +kernel
def t121750 : CertTree := (.conflictDup 3 5 8 10)
theorem t121750_ok : checkTreeNode 12 85 12 [1,4,0,2,11,10,0,8,7,6,3] [] [] t121750 = true := by
  decide +kernel
def t121749 : CertTree := (.conflictDup 0 3 8 11)
theorem t121749_ok : checkTreeNode 12 85 12 [1,4,11,2,0,10,0,8,7,6,3] [] [] t121749 = true := by
  decide +kernel
def t121748 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121748_ok : checkTreeNode 12 85 12 [1,4,0,2,0,10,0,8,7,6,3] [11] [] t121748 = true := by
  decide +kernel
def t121747 : CertTree := (.branch false t160216 [(2,t160217),(4,t160218)])
theorem t121747_ok : checkTreeNode 12 85 12 [1,4,0,2,0,11,8,10,7,6,3] [] [] t121747 = true := by
  dsimp only [t121747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160216_ok,t160217_ok,t160218_ok]
  decide +kernel
def t121746 : CertTree := (.conflictDup 3 5 8 10)
theorem t121746_ok : checkTreeNode 12 85 12 [1,4,0,2,11,0,8,10,7,6,3] [] [] t121746 = true := by
  decide +kernel
def t121745 : CertTree := (.conflictDup 0 3 8 11)
theorem t121745_ok : checkTreeNode 12 85 12 [1,4,11,2,0,0,8,10,7,6,3] [] [] t121745 = true := by
  decide +kernel
def t121744 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121744_ok : checkTreeNode 12 85 12 [1,4,0,2,0,0,8,10,7,6,3] [11] [] t121744 = true := by
  decide +kernel
def t121743 : CertTree := (.conflictDup 5 7 7 9)
theorem t121743_ok : checkTreeNode 12 85 12 [1,4,0,2,0,10,8,11,7,6,3] [] [] t121743 = true := by
  decide +kernel
def t121742 : CertTree := (.conflictDup 3 5 8 10)
theorem t121742_ok : checkTreeNode 12 85 12 [1,4,0,2,11,10,8,0,7,6,3] [] [] t121742 = true := by
  decide +kernel
def t121741 : CertTree := (.conflictDup 0 3 8 11)
theorem t121741_ok : checkTreeNode 12 85 12 [1,4,11,2,0,10,8,0,7,6,3] [] [] t121741 = true := by
  decide +kernel
def t121740 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121740_ok : checkTreeNode 12 85 12 [1,4,0,2,0,10,8,0,7,6,3] [11] [] t121740 = true := by
  decide +kernel
def t121739 : CertTree := (.advance 3 5 t160215)
theorem t121739_ok : checkTreeNode 12 85 12 [1,4,0,2,10,0,8,11,7,6,3] [] [] t121739 = true := by
  dsimp only [t121739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160215_ok]
  decide +kernel
def t121738 : CertTree := (.advance 3 5 t160214)
theorem t121738_ok : checkTreeNode 12 85 12 [1,4,0,2,10,11,8,0,7,6,3] [] [] t121738 = true := by
  dsimp only [t121738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160214_ok]
  decide +kernel
def t121737 : CertTree := (.conflictDup 0 3 8 11)
theorem t121737_ok : checkTreeNode 12 85 12 [1,4,11,2,10,0,8,0,7,6,3] [] [] t121737 = true := by
  decide +kernel
def t121736 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t121736_ok : checkTreeNode 12 85 12 [1,4,0,2,10,0,8,0,7,6,3] [11] [] t121736 = true := by
  decide +kernel
def t121735 : CertTree := (.branch false t160211 [(2,t160212),(4,t160213)])
theorem t121735_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,11,10,7,6,3] [] [] t121735 = true := by
  dsimp only [t121735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160211_ok,t160212_ok,t160213_ok]
  decide +kernel
def t121734 : CertTree := (.conflictDup 3 5 8 10)
theorem t121734_ok : checkTreeNode 12 85 12 [1,4,0,2,11,8,0,10,7,6,3] [] [] t121734 = true := by
  decide +kernel
def t121733 : CertTree := (.conflictDup 0 3 8 11)
theorem t121733_ok : checkTreeNode 12 85 12 [1,4,11,2,0,8,0,10,7,6,3] [] [] t121733 = true := by
  decide +kernel
def t121732 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121732_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,0,10,7,6,3] [11] [] t121732 = true := by
  decide +kernel
def t121731 : CertTree := (.conflictDup 5 7 7 9)
theorem t121731_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,10,11,7,6,3] [] [] t121731 = true := by
  decide +kernel
def t121730 : CertTree := (.conflictDup 3 5 8 10)
theorem t121730_ok : checkTreeNode 12 85 12 [1,4,0,2,11,8,10,0,7,6,3] [] [] t121730 = true := by
  decide +kernel
def t121729 : CertTree := (.conflictDup 0 3 8 11)
theorem t121729_ok : checkTreeNode 12 85 12 [1,4,11,2,0,8,10,0,7,6,3] [] [] t121729 = true := by
  decide +kernel
def t121728 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121728_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,10,0,7,6,3] [11] [] t121728 = true := by
  decide +kernel
def t121727 : CertTree := (.conflictDup 4 6 7 9)
theorem t121727_ok : checkTreeNode 12 85 12 [1,4,0,2,10,8,0,11,7,6,3] [] [] t121727 = true := by
  decide +kernel
def t121726 : CertTree := (.advance 3 5 t160210)
theorem t121726_ok : checkTreeNode 12 85 12 [1,4,0,2,10,8,11,0,7,6,3] [] [] t121726 = true := by
  dsimp only [t121726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160210_ok]
  decide +kernel
def t121725 : CertTree := (.conflictDup 0 3 8 11)
theorem t121725_ok : checkTreeNode 12 85 12 [1,4,11,2,10,8,0,0,7,6,3] [] [] t121725 = true := by
  decide +kernel
def t121724 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t121724_ok : checkTreeNode 12 85 12 [1,4,0,2,10,8,0,0,7,6,3] [11] [] t121724 = true := by
  decide +kernel
def t121723 : CertTree := (.conflictDup 5 7 7 10)
theorem t121723_ok : checkTreeNode 12 85 12 [1,4,0,2,0,10,11,7,8,6,3] [] [] t121723 = true := by
  decide +kernel
def t121722 : CertTree := (.conflictDup 4 6 7 10)
theorem t121722_ok : checkTreeNode 12 85 12 [1,4,0,2,11,10,0,7,8,6,3] [] [] t121722 = true := by
  decide +kernel
def t121721 : CertTree := (.conflictDup 1 4 8 11)
theorem t121721_ok : checkTreeNode 12 85 12 [1,4,11,2,0,10,0,7,8,6,3] [] [] t121721 = true := by
  decide +kernel
def t121720 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121720_ok : checkTreeNode 12 85 12 [1,4,0,2,0,10,0,7,8,6,3] [11] [] t121720 = true := by
  decide +kernel
def t121719 : CertTree := (.advance 3 5 t160209)
theorem t121719_ok : checkTreeNode 12 85 12 [1,4,0,2,10,0,11,7,8,6,3] [] [] t121719 = true := by
  dsimp only [t121719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160209_ok]
  decide +kernel
def t121718 : CertTree := (.conflictDup 4 6 7 10)
theorem t121718_ok : checkTreeNode 12 85 12 [1,4,0,2,10,11,0,7,8,6,3] [] [] t121718 = true := by
  decide +kernel
def t121717 : CertTree := (.conflictDup 1 4 8 11)
theorem t121717_ok : checkTreeNode 12 85 12 [1,4,11,2,10,0,0,7,8,6,3] [] [] t121717 = true := by
  decide +kernel
def t121716 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t121716_ok : checkTreeNode 12 85 12 [1,4,0,2,10,0,0,7,8,6,3] [11] [] t121716 = true := by
  decide +kernel
def t121715 : CertTree := (.conflictDup 5 7 8 11)
theorem t121715_ok : checkTreeNode 12 85 12 [1,4,0,2,0,11,8,7,10,6,3] [] [] t121715 = true := by
  decide +kernel
def t121714 : CertTree := (.branch false t160206 [(2,t160207),(5,t160208)])
theorem t121714_ok : checkTreeNode 12 85 12 [1,4,0,2,11,0,8,7,10,6,3] [] [] t121714 = true := by
  dsimp only [t121714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160206_ok,t160207_ok,t160208_ok]
  decide +kernel
def t121713 : CertTree := (.conflictDup 0 3 8 10)
theorem t121713_ok : checkTreeNode 12 85 12 [1,4,11,2,0,0,8,7,10,6,3] [] [] t121713 = true := by
  decide +kernel
def t121712 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121712_ok : checkTreeNode 12 85 12 [1,4,0,2,0,0,8,7,10,6,3] [11] [] t121712 = true := by
  decide +kernel
def t121711 : CertTree := (.conflictDup 5 7 7 9)
theorem t121711_ok : checkTreeNode 12 85 12 [1,4,0,2,0,10,8,7,11,6,3] [] [] t121711 = true := by
  decide +kernel
def t121710 : CertTree := (.branch false t160203 [(2,t160204),(8,t160205)])
theorem t121710_ok : checkTreeNode 12 85 12 [1,4,0,2,11,10,8,7,0,6,3] [] [] t121710 = true := by
  dsimp only [t121710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160203_ok,t160204_ok,t160205_ok]
  decide +kernel
def t121709 : CertTree := (.conflictDup 1 3 6 8)
theorem t121709_ok : checkTreeNode 12 85 12 [1,4,11,2,0,10,8,7,0,6,3] [] [] t121709 = true := by
  decide +kernel
def t121708 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121708_ok : checkTreeNode 12 85 12 [1,4,0,2,0,10,8,7,0,6,3] [11] [] t121708 = true := by
  decide +kernel
def t121707 : CertTree := (.advance 3 5 t160202)
theorem t121707_ok : checkTreeNode 12 85 12 [1,4,0,2,10,0,8,7,11,6,3] [] [] t121707 = true := by
  dsimp only [t121707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160202_ok]
  decide +kernel
def t121706 : CertTree := (.advance 3 5 t160201)
theorem t121706_ok : checkTreeNode 12 85 12 [1,4,0,2,10,11,8,7,0,6,3] [] [] t121706 = true := by
  dsimp only [t121706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160201_ok]
  decide +kernel
def t121705 : CertTree := (.conflictDup 1 3 6 8)
theorem t121705_ok : checkTreeNode 12 85 12 [1,4,11,2,10,0,8,7,0,6,3] [] [] t121705 = true := by
  decide +kernel
def t121704 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t121704_ok : checkTreeNode 12 85 12 [1,4,0,2,10,0,8,7,0,6,3] [11] [] t121704 = true := by
  decide +kernel
def t121703 : CertTree := (.conflictDup 5 7 8 11)
theorem t121703_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,11,7,10,6,3] [] [] t121703 = true := by
  decide +kernel
def t121702 : CertTree := (.conflictDup 4 6 8 11)
theorem t121702_ok : checkTreeNode 12 85 12 [1,4,0,2,11,8,0,7,10,6,3] [] [] t121702 = true := by
  decide +kernel
def t121701 : CertTree := (.conflictDup 0 3 8 10)
theorem t121701_ok : checkTreeNode 12 85 12 [1,4,11,2,0,8,0,7,10,6,3] [] [] t121701 = true := by
  decide +kernel
def t121700 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121700_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,0,7,10,6,3] [11] [] t121700 = true := by
  decide +kernel
def t121699 : CertTree := (.conflictDup 6 8 8 10)
theorem t121699_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,10,7,11,6,3] [] [] t121699 = true := by
  decide +kernel
def t121698 : CertTree := (.branch false t160198 [(2,t160199),(8,t160200)])
theorem t121698_ok : checkTreeNode 12 85 12 [1,4,0,2,11,8,10,7,0,6,3] [] [] t121698 = true := by
  dsimp only [t121698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160198_ok,t160199_ok,t160200_ok]
  decide +kernel
def t121697 : CertTree := (.conflictDup 1 4 6 8)
theorem t121697_ok : checkTreeNode 12 85 12 [1,4,11,2,0,8,10,7,0,6,3] [] [] t121697 = true := by
  decide +kernel
def t121696 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121696_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,10,7,0,6,3] [11] [] t121696 = true := by
  decide +kernel
def t121695 : CertTree := (.conflictDup 3 6 8 11)
theorem t121695_ok : checkTreeNode 12 85 12 [1,4,0,2,10,8,0,7,11,6,3] [] [] t121695 = true := by
  decide +kernel
def t121694 : CertTree := (.conflictDup 4 6 6 8)
theorem t121694_ok : checkTreeNode 12 85 12 [1,4,0,2,10,8,11,7,0,6,3] [] [] t121694 = true := by
  decide +kernel
def t121693 : CertTree := (.conflictDup 0 4 4 6)
theorem t121693_ok : checkTreeNode 12 85 12 [1,4,11,2,10,8,0,7,0,6,3] [] [] t121693 = true := by
  decide +kernel
def t121692 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121692_ok : checkTreeNode 12 85 12 [1,4,0,2,10,8,0,7,0,6,3] [11] [] t121692 = true := by
  decide +kernel
def t121691 : CertTree := (.branch false t160194 [(2,t160195),(5,t160196),(6,t160197)])
theorem t121691_ok : checkTreeNode 12 85 12 [1,4,0,2,8,0,0,7,11,6,3] [] [] t121691 = true := by
  dsimp only [t121691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160194_ok,t160195_ok,t160196_ok,t160197_ok]
  decide +kernel
def t121690 : CertTree := (.branch false t160190 [(2,t160191),(5,t160192),(8,t160193)])
theorem t121690_ok : checkTreeNode 12 85 12 [1,4,0,2,8,0,11,7,0,6,3] [] [] t121690 = true := by
  dsimp only [t121690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160190_ok,t160191_ok,t160192_ok,t160193_ok]
  decide +kernel
def t121689 : CertTree := (.branch false t160186 [(2,t160187),(6,t160188),(8,t160189)])
theorem t121689_ok : checkTreeNode 12 85 12 [1,4,0,2,8,11,0,7,0,6,3] [] [] t121689 = true := by
  dsimp only [t121689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160186_ok,t160187_ok,t160188_ok,t160189_ok]
  decide +kernel
def t121688 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t121688_ok : checkTreeNode 12 85 12 [1,4,11,2,8,0,0,7,0,6,3] [] [] t121688 = true := by
  decide +kernel
def t121687 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t121687_ok : checkTreeNode 12 85 12 [1,4,0,2,8,0,0,7,0,6,3] [11] [] t121687 = true := by
  decide +kernel
def t121686 : CertTree := (.advance 3 5 t160185)
theorem t121686_ok : checkTreeNode 12 85 12 [1,4,0,2,10,0,7,11,8,6,3] [] [] t121686 = true := by
  dsimp only [t121686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160185_ok]
  decide +kernel
def t121685 : CertTree := (.advance 3 5 t160184)
theorem t121685_ok : checkTreeNode 12 85 12 [1,4,0,2,10,11,7,0,8,6,3] [] [] t121685 = true := by
  dsimp only [t121685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160184_ok]
  decide +kernel
def t121684 : CertTree := (.conflictDup 1 4 8 11)
theorem t121684_ok : checkTreeNode 12 85 12 [1,4,11,2,10,0,7,0,8,6,3] [] [] t121684 = true := by
  decide +kernel
def t121683 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t121683_ok : checkTreeNode 12 85 12 [1,4,0,2,10,0,7,0,8,6,3] [11] [] t121683 = true := by
  decide +kernel
def t121682 : CertTree := (.conflictDup 5 7 7 9)
theorem t121682_ok : checkTreeNode 12 85 12 [1,4,0,2,0,11,7,8,10,6,3] [] [] t121682 = true := by
  decide +kernel
def t121681 : CertTree := (.branch false t160181 [(2,t160182),(5,t160183)])
theorem t121681_ok : checkTreeNode 12 85 12 [1,4,0,2,11,0,7,8,10,6,3] [] [] t121681 = true := by
  dsimp only [t121681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160181_ok,t160182_ok,t160183_ok]
  decide +kernel
def t121680 : CertTree := (.conflictDup 0 3 8 10)
theorem t121680_ok : checkTreeNode 12 85 12 [1,4,11,2,0,0,7,8,10,6,3] [] [] t121680 = true := by
  decide +kernel
def t121679 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121679_ok : checkTreeNode 12 85 12 [1,4,0,2,0,0,7,8,10,6,3] [11] [] t121679 = true := by
  decide +kernel
def t121678 : CertTree := (.conflictDup 5 7 8 10)
theorem t121678_ok : checkTreeNode 12 85 12 [1,4,0,2,0,10,7,8,11,6,3] [] [] t121678 = true := by
  decide +kernel
def t121677 : CertTree := (.branch false t160178 [(2,t160179),(8,t160180)])
theorem t121677_ok : checkTreeNode 12 85 12 [1,4,0,2,11,10,7,8,0,6,3] [] [] t121677 = true := by
  dsimp only [t121677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160178_ok,t160179_ok,t160180_ok]
  decide +kernel
def t121676 : CertTree := (.conflictDup 1 3 6 8)
theorem t121676_ok : checkTreeNode 12 85 12 [1,4,11,2,0,10,7,8,0,6,3] [] [] t121676 = true := by
  decide +kernel
def t121675 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121675_ok : checkTreeNode 12 85 12 [1,4,0,2,0,10,7,8,0,6,3] [11] [] t121675 = true := by
  decide +kernel
def t121674 : CertTree := (.advance 3 5 t160177)
theorem t121674_ok : checkTreeNode 12 85 12 [1,4,0,2,10,0,7,8,11,6,3] [] [] t121674 = true := by
  dsimp only [t121674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160177_ok]
  decide +kernel
def t121673 : CertTree := (.advance 3 5 t160176)
theorem t121673_ok : checkTreeNode 12 85 12 [1,4,0,2,10,11,7,8,0,6,3] [] [] t121673 = true := by
  dsimp only [t121673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160176_ok]
  decide +kernel
def t121672 : CertTree := (.conflictDup 1 3 6 8)
theorem t121672_ok : checkTreeNode 12 85 12 [1,4,11,2,10,0,7,8,0,6,3] [] [] t121672 = true := by
  decide +kernel
def t121671 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t121671_ok : checkTreeNode 12 85 12 [1,4,0,2,10,0,7,8,0,6,3] [11] [] t121671 = true := by
  decide +kernel
def t121670 : CertTree := (.branch false t160173 [(2,t160174),(4,t160175)])
theorem t121670_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,7,11,10,6,3] [] [] t121670 = true := by
  dsimp only [t121670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160173_ok,t160174_ok,t160175_ok]
  decide +kernel
def t121669 : CertTree := (.conflictDup 4 6 8 11)
theorem t121669_ok : checkTreeNode 12 85 12 [1,4,0,2,11,8,7,0,10,6,3] [] [] t121669 = true := by
  decide +kernel
def t121668 : CertTree := (.conflictDup 0 3 8 10)
theorem t121668_ok : checkTreeNode 12 85 12 [1,4,11,2,0,8,7,0,10,6,3] [] [] t121668 = true := by
  decide +kernel
def t121667 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121667_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,7,0,10,6,3] [11] [] t121667 = true := by
  decide +kernel
def t121666 : CertTree := (.conflictDup 6 8 8 10)
theorem t121666_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,7,10,11,6,3] [] [] t121666 = true := by
  decide +kernel
def t121665 : CertTree := (.branch false t160170 [(2,t160171),(8,t160172)])
theorem t121665_ok : checkTreeNode 12 85 12 [1,4,0,2,11,8,7,10,0,6,3] [] [] t121665 = true := by
  dsimp only [t121665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160170_ok,t160171_ok,t160172_ok]
  decide +kernel
def t121664 : CertTree := (.conflictDup 1 4 6 8)
theorem t121664_ok : checkTreeNode 12 85 12 [1,4,11,2,0,8,7,10,0,6,3] [] [] t121664 = true := by
  decide +kernel
def t121663 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121663_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,7,10,0,6,3] [11] [] t121663 = true := by
  decide +kernel
def t121662 : CertTree := (.conflictDup 3 6 8 11)
theorem t121662_ok : checkTreeNode 12 85 12 [1,4,0,2,10,8,7,0,11,6,3] [] [] t121662 = true := by
  decide +kernel
def t121661 : CertTree := (.conflictDup 4 6 6 8)
theorem t121661_ok : checkTreeNode 12 85 12 [1,4,0,2,10,8,7,11,0,6,3] [] [] t121661 = true := by
  decide +kernel
def t121660 : CertTree := (.conflictDup 1 3 5 7)
theorem t121660_ok : checkTreeNode 12 85 12 [1,4,11,2,10,8,7,0,0,6,3] [] [] t121660 = true := by
  decide +kernel
def t121659 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t121659_ok : checkTreeNode 12 85 12 [1,4,0,2,10,8,7,0,0,6,3] [11] [] t121659 = true := by
  decide +kernel
def t121658 : CertTree := (.branch false t160166 [(2,t160167),(5,t160168),(7,t160169)])
theorem t121658_ok : checkTreeNode 12 85 12 [1,4,0,2,8,0,7,0,11,6,3] [] [] t121658 = true := by
  dsimp only [t121658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160166_ok,t160167_ok,t160168_ok,t160169_ok]
  decide +kernel
def t121657 : CertTree := (.branch false t160162 [(2,t160163),(5,t160164),(8,t160165)])
theorem t121657_ok : checkTreeNode 12 85 12 [1,4,0,2,8,0,7,11,0,6,3] [] [] t121657 = true := by
  dsimp only [t121657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160162_ok,t160163_ok,t160164_ok,t160165_ok]
  decide +kernel
def t121656 : CertTree := (.branch false t160158 [(2,t160159),(7,t160160),(8,t160161)])
theorem t121656_ok : checkTreeNode 12 85 12 [1,4,0,2,8,11,7,0,0,6,3] [] [] t121656 = true := by
  dsimp only [t121656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160158_ok,t160159_ok,t160160_ok,t160161_ok]
  decide +kernel
def t121655 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t121655_ok : checkTreeNode 12 85 12 [1,4,11,2,8,0,7,0,0,6,3] [] [] t121655 = true := by
  decide +kernel
def t121654 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t121654_ok : checkTreeNode 12 85 12 [1,4,0,2,8,0,7,0,0,6,3] [11] [] t121654 = true := by
  decide +kernel
def t121653 : CertTree := (.conflictDup 5 7 7 9)
theorem t121653_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,11,10,8,6,3] [] [] t121653 = true := by
  decide +kernel
def t121652 : CertTree := (.conflictDup 4 6 7 9)
theorem t121652_ok : checkTreeNode 12 85 12 [1,4,0,2,11,7,0,10,8,6,3] [] [] t121652 = true := by
  decide +kernel
def t121651 : CertTree := (.conflictDup 1 4 8 11)
theorem t121651_ok : checkTreeNode 12 85 12 [1,4,11,2,0,7,0,10,8,6,3] [] [] t121651 = true := by
  decide +kernel
def t121650 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121650_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,0,10,8,6,3] [11] [] t121650 = true := by
  decide +kernel
def t121649 : CertTree := (.conflictDup 6 8 8 11)
theorem t121649_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,11,8,10,6,3] [] [] t121649 = true := by
  decide +kernel
def t121648 : CertTree := (.conflictDup 4 6 7 9)
theorem t121648_ok : checkTreeNode 12 85 12 [1,4,0,2,11,7,0,8,10,6,3] [] [] t121648 = true := by
  decide +kernel
def t121647 : CertTree := (.conflictDup 0 3 8 10)
theorem t121647_ok : checkTreeNode 12 85 12 [1,4,11,2,0,7,0,8,10,6,3] [] [] t121647 = true := by
  decide +kernel
def t121646 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121646_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,0,8,10,6,3] [11] [] t121646 = true := by
  decide +kernel
def t121645 : CertTree := (.conflictDup 5 7 8 10)
theorem t121645_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,10,8,11,6,3] [] [] t121645 = true := by
  decide +kernel
def t121644 : CertTree := (.conflictDup 4 6 6 8)
theorem t121644_ok : checkTreeNode 12 85 12 [1,4,0,2,11,7,10,8,0,6,3] [] [] t121644 = true := by
  decide +kernel
def t121643 : CertTree := (.conflictDup 0 4 6 8)
theorem t121643_ok : checkTreeNode 12 85 12 [1,4,11,2,0,7,10,8,0,6,3] [] [] t121643 = true := by
  decide +kernel
def t121642 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121642_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,10,8,0,6,3] [11] [] t121642 = true := by
  decide +kernel
def t121641 : CertTree := (.conflictDup 4 6 8 10)
theorem t121641_ok : checkTreeNode 12 85 12 [1,4,0,2,10,7,0,8,11,6,3] [] [] t121641 = true := by
  decide +kernel
def t121640 : CertTree := (.conflictDup 3 6 6 8)
theorem t121640_ok : checkTreeNode 12 85 12 [1,4,0,2,10,7,11,8,0,6,3] [] [] t121640 = true := by
  decide +kernel
def t121639 : CertTree := (.conflictDup 1 4 4 6)
theorem t121639_ok : checkTreeNode 12 85 12 [1,4,11,2,10,7,0,8,0,6,3] [] [] t121639 = true := by
  decide +kernel
def t121638 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121638_ok : checkTreeNode 12 85 12 [1,4,0,2,10,7,0,8,0,6,3] [11] [] t121638 = true := by
  decide +kernel
def t121637 : CertTree := (.conflictDup 6 8 8 11)
theorem t121637_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,8,11,10,6,3] [] [] t121637 = true := by
  decide +kernel
def t121636 : CertTree := (.branch false t160155 [(2,t160156),(7,t160157)])
theorem t121636_ok : checkTreeNode 12 85 12 [1,4,0,2,11,7,8,0,10,6,3] [] [] t121636 = true := by
  dsimp only [t121636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160155_ok,t160156_ok,t160157_ok]
  decide +kernel
def t121635 : CertTree := (.conflictDup 0 3 8 10)
theorem t121635_ok : checkTreeNode 12 85 12 [1,4,11,2,0,7,8,0,10,6,3] [] [] t121635 = true := by
  decide +kernel
def t121634 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121634_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,8,0,10,6,3] [11] [] t121634 = true := by
  decide +kernel
def t121633 : CertTree := (.branch false t160152 [(2,t160153),(4,t160154)])
theorem t121633_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,8,10,11,6,3] [] [] t121633 = true := by
  dsimp only [t121633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160152_ok,t160153_ok,t160154_ok]
  decide +kernel
def t121632 : CertTree := (.conflictDup 4 6 6 8)
theorem t121632_ok : checkTreeNode 12 85 12 [1,4,0,2,11,7,8,10,0,6,3] [] [] t121632 = true := by
  decide +kernel
def t121631 : CertTree := (.conflictDup 0 4 6 8)
theorem t121631_ok : checkTreeNode 12 85 12 [1,4,11,2,0,7,8,10,0,6,3] [] [] t121631 = true := by
  decide +kernel
def t121630 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121630_ok : checkTreeNode 12 85 12 [1,4,0,2,0,7,8,10,0,6,3] [11] [] t121630 = true := by
  decide +kernel
def t121629 : CertTree := (.conflictDup 4 6 8 10)
theorem t121629_ok : checkTreeNode 12 85 12 [1,4,0,2,10,7,8,0,11,6,3] [] [] t121629 = true := by
  decide +kernel
def t121628 : CertTree := (.conflictDup 3 6 6 8)
theorem t121628_ok : checkTreeNode 12 85 12 [1,4,0,2,10,7,8,11,0,6,3] [] [] t121628 = true := by
  decide +kernel
def t121627 : CertTree := (.conflictDup 1 3 5 7)
theorem t121627_ok : checkTreeNode 12 85 12 [1,4,11,2,10,7,8,0,0,6,3] [] [] t121627 = true := by
  decide +kernel
def t121626 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t121626_ok : checkTreeNode 12 85 12 [1,4,0,2,10,7,8,0,0,6,3] [11] [] t121626 = true := by
  decide +kernel
def t84755 : CertTree := (.branch false t121752 [(2,t121753),(4,t121754),(5,t121755)])
theorem t84755_ok : checkTreeNode 12 85 11 [1,4,0,2,0,0,10,8,7,6,3] [] [] t84755 = true := by
  dsimp only [t84755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121752_ok,t121753_ok,t121754_ok,t121755_ok]
  decide +kernel
def t84754 : CertTree := (.branch false t121748 [(2,t121749),(4,t121750),(6,t121751)])
theorem t84754_ok : checkTreeNode 12 85 11 [1,4,0,2,0,10,0,8,7,6,3] [] [] t84754 = true := by
  dsimp only [t84754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121748_ok,t121749_ok,t121750_ok,t121751_ok]
  decide +kernel
def t84753 : CertTree := (.dual 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] [])
theorem t84753_ok : checkTreeNode 12 85 11 [1,4,0,2,10,0,0,8,7,6,3] [] [] t84753 = true := by
  decide +kernel
def t84752 : CertTree := (.conflictDup 1 4 8 11)
theorem t84752_ok : checkTreeNode 12 85 11 [1,4,10,2,0,0,0,8,7,6,3] [] [] t84752 = true := by
  decide +kernel
def t84751 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t84751_ok : checkTreeNode 12 85 11 [1,4,0,2,0,0,0,8,7,6,3] [10] [] t84751 = true := by
  decide +kernel
def t84750 : CertTree := (.branch false t121744 [(2,t121745),(4,t121746),(5,t121747)])
theorem t84750_ok : checkTreeNode 12 85 11 [1,4,0,2,0,0,8,10,7,6,3] [] [] t84750 = true := by
  dsimp only [t84750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121744_ok,t121745_ok,t121746_ok,t121747_ok]
  decide +kernel
def t84749 : CertTree := (.branch false t121740 [(2,t121741),(4,t121742),(7,t121743)])
theorem t84749_ok : checkTreeNode 12 85 11 [1,4,0,2,0,10,8,0,7,6,3] [] [] t84749 = true := by
  dsimp only [t84749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121740_ok,t121741_ok,t121742_ok,t121743_ok]
  decide +kernel
def t84748 : CertTree := (.branch false t121736 [(2,t121737),(5,t121738),(7,t121739)])
theorem t84748_ok : checkTreeNode 12 85 11 [1,4,0,2,10,0,8,0,7,6,3] [] [] t84748 = true := by
  dsimp only [t84748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121736_ok,t121737_ok,t121738_ok,t121739_ok]
  decide +kernel
def t84747 : CertTree := (.conflictDup 1 4 8 11)
theorem t84747_ok : checkTreeNode 12 85 11 [1,4,10,2,0,0,8,0,7,6,3] [] [] t84747 = true := by
  decide +kernel
def t84746 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t84746_ok : checkTreeNode 12 85 11 [1,4,0,2,0,0,8,0,7,6,3] [10] [] t84746 = true := by
  decide +kernel
def t84745 : CertTree := (.branch false t121732 [(2,t121733),(4,t121734),(6,t121735)])
theorem t84745_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,0,10,7,6,3] [] [] t84745 = true := by
  dsimp only [t84745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121732_ok,t121733_ok,t121734_ok,t121735_ok]
  decide +kernel
def t84744 : CertTree := (.branch false t121728 [(2,t121729),(4,t121730),(7,t121731)])
theorem t84744_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,10,0,7,6,3] [] [] t84744 = true := by
  dsimp only [t84744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121728_ok,t121729_ok,t121730_ok,t121731_ok]
  decide +kernel
def t84743 : CertTree := (.branch false t121724 [(2,t121725),(6,t121726),(7,t121727)])
theorem t84743_ok : checkTreeNode 12 85 11 [1,4,0,2,10,8,0,0,7,6,3] [] [] t84743 = true := by
  dsimp only [t84743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121724_ok,t121725_ok,t121726_ok,t121727_ok]
  decide +kernel
def t84742 : CertTree := (.conflictDup 1 4 8 11)
theorem t84742_ok : checkTreeNode 12 85 11 [1,4,10,2,0,8,0,0,7,6,3] [] [] t84742 = true := by
  decide +kernel
def t84741 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t84741_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,0,0,7,6,3] [10] [] t84741 = true := by
  decide +kernel
def t84740 : CertTree := (.conflictDup 6 8 8 11)
theorem t84740_ok : checkTreeNode 12 85 11 [1,4,0,2,0,0,10,7,8,6,3] [] [] t84740 = true := by
  decide +kernel
def t84739 : CertTree := (.branch false t121720 [(2,t121721),(4,t121722),(6,t121723)])
theorem t84739_ok : checkTreeNode 12 85 11 [1,4,0,2,0,10,0,7,8,6,3] [] [] t84739 = true := by
  dsimp only [t84739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121720_ok,t121721_ok,t121722_ok,t121723_ok]
  decide +kernel
def t84738 : CertTree := (.branch false t121716 [(2,t121717),(5,t121718),(6,t121719)])
theorem t84738_ok : checkTreeNode 12 85 11 [1,4,0,2,10,0,0,7,8,6,3] [] [] t84738 = true := by
  dsimp only [t84738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121716_ok,t121717_ok,t121718_ok,t121719_ok]
  decide +kernel
def t84737 : CertTree := (.conflictDup 0 4 8 11)
theorem t84737_ok : checkTreeNode 12 85 11 [1,4,10,2,0,0,0,7,8,6,3] [] [] t84737 = true := by
  decide +kernel
def t84736 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t84736_ok : checkTreeNode 12 85 11 [1,4,0,2,0,0,0,7,8,6,3] [10] [] t84736 = true := by
  decide +kernel
def t84735 : CertTree := (.branch false t121712 [(2,t121713),(4,t121714),(5,t121715)])
theorem t84735_ok : checkTreeNode 12 85 11 [1,4,0,2,0,0,8,7,10,6,3] [] [] t84735 = true := by
  dsimp only [t84735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121712_ok,t121713_ok,t121714_ok,t121715_ok]
  decide +kernel
def t84734 : CertTree := (.branch false t121708 [(2,t121709),(4,t121710),(8,t121711)])
theorem t84734_ok : checkTreeNode 12 85 11 [1,4,0,2,0,10,8,7,0,6,3] [] [] t84734 = true := by
  dsimp only [t84734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121708_ok,t121709_ok,t121710_ok,t121711_ok]
  decide +kernel
def t84733 : CertTree := (.branch false t121704 [(2,t121705),(5,t121706),(8,t121707)])
theorem t84733_ok : checkTreeNode 12 85 11 [1,4,0,2,10,0,8,7,0,6,3] [] [] t84733 = true := by
  dsimp only [t84733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121704_ok,t121705_ok,t121706_ok,t121707_ok]
  decide +kernel
def t84732 : CertTree := (.conflictDup 0 3 6 8)
theorem t84732_ok : checkTreeNode 12 85 11 [1,4,10,2,0,0,8,7,0,6,3] [] [] t84732 = true := by
  decide +kernel
def t84731 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t84731_ok : checkTreeNode 12 85 11 [1,4,0,2,0,0,8,7,0,6,3] [10] [] t84731 = true := by
  decide +kernel
def t84730 : CertTree := (.branch false t121700 [(2,t121701),(4,t121702),(6,t121703)])
theorem t84730_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,0,7,10,6,3] [] [] t84730 = true := by
  dsimp only [t84730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121700_ok,t121701_ok,t121702_ok,t121703_ok]
  decide +kernel
def t84729 : CertTree := (.branch false t121696 [(2,t121697),(4,t121698),(8,t121699)])
theorem t84729_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,10,7,0,6,3] [] [] t84729 = true := by
  dsimp only [t84729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121696_ok,t121697_ok,t121698_ok,t121699_ok]
  decide +kernel
def t84728 : CertTree := (.branch false t121692 [(2,t121693),(6,t121694),(8,t121695)])
theorem t84728_ok : checkTreeNode 12 85 11 [1,4,0,2,10,8,0,7,0,6,3] [] [] t84728 = true := by
  dsimp only [t84728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121692_ok,t121693_ok,t121694_ok,t121695_ok]
  decide +kernel
def t84727 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t84727_ok : checkTreeNode 12 85 11 [1,4,10,2,0,8,0,7,0,6,3] [] [] t84727 = true := by
  decide +kernel
def t84726 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84726_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,0,7,0,6,3] [10] [] t84726 = true := by
  decide +kernel
def t84725 : CertTree := (.branch false t121687 [(2,t121688),(5,t121689),(6,t121690),(8,t121691)])
theorem t84725_ok : checkTreeNode 12 85 11 [1,4,0,2,8,0,0,7,0,6,3] [] [] t84725 = true := by
  dsimp only [t84725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121687_ok,t121688_ok,t121689_ok,t121690_ok,t121691_ok]
  decide +kernel
def t84724 : CertTree := (.conflictDup 6 8 8 11)
theorem t84724_ok : checkTreeNode 12 85 11 [1,4,0,2,0,0,7,10,8,6,3] [] [] t84724 = true := by
  decide +kernel
def t84723 : CertTree := (.conflictDup 5 7 8 11)
theorem t84723_ok : checkTreeNode 12 85 11 [1,4,0,2,0,10,7,0,8,6,3] [] [] t84723 = true := by
  decide +kernel
def t84722 : CertTree := (.branch false t121683 [(2,t121684),(5,t121685),(7,t121686)])
theorem t84722_ok : checkTreeNode 12 85 11 [1,4,0,2,10,0,7,0,8,6,3] [] [] t84722 = true := by
  dsimp only [t84722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121683_ok,t121684_ok,t121685_ok,t121686_ok]
  decide +kernel
def t84721 : CertTree := (.conflictDup 0 4 8 11)
theorem t84721_ok : checkTreeNode 12 85 11 [1,4,10,2,0,0,7,0,8,6,3] [] [] t84721 = true := by
  decide +kernel
def t84720 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t84720_ok : checkTreeNode 12 85 11 [1,4,0,2,0,0,7,0,8,6,3] [10] [] t84720 = true := by
  decide +kernel
def t84719 : CertTree := (.branch false t121679 [(2,t121680),(4,t121681),(5,t121682)])
theorem t84719_ok : checkTreeNode 12 85 11 [1,4,0,2,0,0,7,8,10,6,3] [] [] t84719 = true := by
  dsimp only [t84719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121679_ok,t121680_ok,t121681_ok,t121682_ok]
  decide +kernel
def t84718 : CertTree := (.branch false t121675 [(2,t121676),(4,t121677),(8,t121678)])
theorem t84718_ok : checkTreeNode 12 85 11 [1,4,0,2,0,10,7,8,0,6,3] [] [] t84718 = true := by
  dsimp only [t84718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121675_ok,t121676_ok,t121677_ok,t121678_ok]
  decide +kernel
def t84717 : CertTree := (.branch false t121671 [(2,t121672),(5,t121673),(8,t121674)])
theorem t84717_ok : checkTreeNode 12 85 11 [1,4,0,2,10,0,7,8,0,6,3] [] [] t84717 = true := by
  dsimp only [t84717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121671_ok,t121672_ok,t121673_ok,t121674_ok]
  decide +kernel
def t84716 : CertTree := (.conflictDup 0 3 6 8)
theorem t84716_ok : checkTreeNode 12 85 11 [1,4,10,2,0,0,7,8,0,6,3] [] [] t84716 = true := by
  decide +kernel
def t84715 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t84715_ok : checkTreeNode 12 85 11 [1,4,0,2,0,0,7,8,0,6,3] [10] [] t84715 = true := by
  decide +kernel
def t84714 : CertTree := (.branch false t121667 [(2,t121668),(4,t121669),(7,t121670)])
theorem t84714_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,7,0,10,6,3] [] [] t84714 = true := by
  dsimp only [t84714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121667_ok,t121668_ok,t121669_ok,t121670_ok]
  decide +kernel
def t84713 : CertTree := (.branch false t121663 [(2,t121664),(4,t121665),(8,t121666)])
theorem t84713_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,7,10,0,6,3] [] [] t84713 = true := by
  dsimp only [t84713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121663_ok,t121664_ok,t121665_ok,t121666_ok]
  decide +kernel
def t84712 : CertTree := (.branch false t121659 [(2,t121660),(7,t121661),(8,t121662)])
theorem t84712_ok : checkTreeNode 12 85 11 [1,4,0,2,10,8,7,0,0,6,3] [] [] t84712 = true := by
  dsimp only [t84712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121659_ok,t121660_ok,t121661_ok,t121662_ok]
  decide +kernel
def t84711 : CertTree := (.conflictDup 0 3 5 7)
theorem t84711_ok : checkTreeNode 12 85 11 [1,4,10,2,0,8,7,0,0,6,3] [] [] t84711 = true := by
  decide +kernel
def t84710 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84710_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,7,0,0,6,3] [10] [] t84710 = true := by
  decide +kernel
def t84709 : CertTree := (.branch false t121654 [(2,t121655),(5,t121656),(7,t121657),(8,t121658)])
theorem t84709_ok : checkTreeNode 12 85 11 [1,4,0,2,8,0,7,0,0,6,3] [] [] t84709 = true := by
  dsimp only [t84709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121654_ok,t121655_ok,t121656_ok,t121657_ok,t121658_ok]
  decide +kernel
def t84708 : CertTree := (.branch false t121650 [(2,t121651),(4,t121652),(6,t121653)])
theorem t84708_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,0,10,8,6,3] [] [] t84708 = true := by
  dsimp only [t84708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121650_ok,t121651_ok,t121652_ok,t121653_ok]
  decide +kernel
def t84707 : CertTree := (.conflictDup 5 7 8 11)
theorem t84707_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,10,0,8,6,3] [] [] t84707 = true := by
  decide +kernel
def t84706 : CertTree := (.conflictDup 4 6 8 11)
theorem t84706_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,0,0,8,6,3] [] [] t84706 = true := by
  decide +kernel
def t84705 : CertTree := (.conflictDup 0 4 8 11)
theorem t84705_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,0,0,8,6,3] [] [] t84705 = true := by
  decide +kernel
def t84704 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t84704_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,0,0,8,6,3] [10] [] t84704 = true := by
  decide +kernel
def t84703 : CertTree := (.branch false t121646 [(2,t121647),(4,t121648),(6,t121649)])
theorem t84703_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,0,8,10,6,3] [] [] t84703 = true := by
  dsimp only [t84703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121646_ok,t121647_ok,t121648_ok,t121649_ok]
  decide +kernel
def t84702 : CertTree := (.branch false t121642 [(2,t121643),(4,t121644),(8,t121645)])
theorem t84702_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,10,8,0,6,3] [] [] t84702 = true := by
  dsimp only [t84702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121642_ok,t121643_ok,t121644_ok,t121645_ok]
  decide +kernel
def t84701 : CertTree := (.branch false t121638 [(2,t121639),(6,t121640),(8,t121641)])
theorem t84701_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,0,8,0,6,3] [] [] t84701 = true := by
  dsimp only [t84701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121638_ok,t121639_ok,t121640_ok,t121641_ok]
  decide +kernel
def t84700 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t84700_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,0,8,0,6,3] [] [] t84700 = true := by
  decide +kernel
def t84699 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84699_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,0,8,0,6,3] [10] [] t84699 = true := by
  decide +kernel
def t84698 : CertTree := (.branch false t121634 [(2,t121635),(4,t121636),(7,t121637)])
theorem t84698_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,8,0,10,6,3] [] [] t84698 = true := by
  dsimp only [t84698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121634_ok,t121635_ok,t121636_ok,t121637_ok]
  decide +kernel
def t84697 : CertTree := (.branch false t121630 [(2,t121631),(4,t121632),(8,t121633)])
theorem t84697_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,8,10,0,6,3] [] [] t84697 = true := by
  dsimp only [t84697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121630_ok,t121631_ok,t121632_ok,t121633_ok]
  decide +kernel
def t84696 : CertTree := (.branch false t121626 [(2,t121627),(7,t121628),(8,t121629)])
theorem t84696_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,8,0,0,6,3] [] [] t84696 = true := by
  dsimp only [t84696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121626_ok,t121627_ok,t121628_ok,t121629_ok]
  decide +kernel
def t84695 : CertTree := (.conflictDup 0 3 5 7)
theorem t84695_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,8,0,0,6,3] [] [] t84695 = true := by
  decide +kernel
def t84694 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84694_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,8,0,0,6,3] [10] [] t84694 = true := by
  decide +kernel
def t48736 : CertTree := (.branch false t84751 [(2,t84752),(4,t84753),(5,t84754),(6,t84755)])
theorem t48736_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,0,8,7,6,3] [] [] t48736 = true := by
  dsimp only [t48736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84751_ok,t84752_ok,t84753_ok,t84754_ok,t84755_ok]
  decide +kernel
def t48735 : CertTree := (.branch false t84746 [(2,t84747),(4,t84748),(5,t84749),(7,t84750)])
theorem t48735_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,8,0,7,6,3] [] [] t48735 = true := by
  dsimp only [t48735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84746_ok,t84747_ok,t84748_ok,t84749_ok,t84750_ok]
  decide +kernel
def t48734 : CertTree := (.branch false t84741 [(2,t84742),(4,t84743),(6,t84744),(7,t84745)])
theorem t48734_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,0,0,7,6,3] [] [] t48734 = true := by
  dsimp only [t48734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84741_ok,t84742_ok,t84743_ok,t84744_ok,t84745_ok]
  decide +kernel
def t48733 : CertTree := (.branch false t84736 [(2,t84737),(4,t84738),(5,t84739),(6,t84740)])
theorem t48733_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,0,7,8,6,3] [] [] t48733 = true := by
  dsimp only [t48733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84736_ok,t84737_ok,t84738_ok,t84739_ok,t84740_ok]
  decide +kernel
def t48732 : CertTree := (.branch false t84731 [(2,t84732),(4,t84733),(5,t84734),(8,t84735)])
theorem t48732_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,8,7,0,6,3] [] [] t48732 = true := by
  dsimp only [t48732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84731_ok,t84732_ok,t84733_ok,t84734_ok,t84735_ok]
  decide +kernel
def t48731 : CertTree := (.branch false t84726 [(2,t84727),(4,t84728),(6,t84729),(8,t84730)])
theorem t48731_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,0,7,0,6,3] [] [] t48731 = true := by
  dsimp only [t48731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84726_ok,t84727_ok,t84728_ok,t84729_ok,t84730_ok]
  decide +kernel
def t48730 : CertTree := (.advance 3 5 t84725)
theorem t48730_ok : checkTreeNode 12 85 10 [1,4,0,2,8,0,0,7,0,6,3] [] [] t48730 = true := by
  dsimp only [t48730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84725_ok]
  decide +kernel
def t48729 : CertTree := (.branch false t84720 [(2,t84721),(4,t84722),(5,t84723),(7,t84724)])
theorem t48729_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,7,0,8,6,3] [] [] t48729 = true := by
  dsimp only [t48729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84720_ok,t84721_ok,t84722_ok,t84723_ok,t84724_ok]
  decide +kernel
def t48728 : CertTree := (.branch false t84715 [(2,t84716),(4,t84717),(5,t84718),(8,t84719)])
theorem t48728_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,7,8,0,6,3] [] [] t48728 = true := by
  dsimp only [t48728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84715_ok,t84716_ok,t84717_ok,t84718_ok,t84719_ok]
  decide +kernel
def t48727 : CertTree := (.branch false t84710 [(2,t84711),(4,t84712),(7,t84713),(8,t84714)])
theorem t48727_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,7,0,0,6,3] [] [] t48727 = true := by
  dsimp only [t48727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84710_ok,t84711_ok,t84712_ok,t84713_ok,t84714_ok]
  decide +kernel
def t48726 : CertTree := (.advance 3 5 t84709)
theorem t48726_ok : checkTreeNode 12 85 10 [1,4,0,2,8,0,7,0,0,6,3] [] [] t48726 = true := by
  dsimp only [t48726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84709_ok]
  decide +kernel
def t48725 : CertTree := (.branch false t84704 [(2,t84705),(4,t84706),(6,t84707),(7,t84708)])
theorem t48725_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,0,0,8,6,3] [] [] t48725 = true := by
  dsimp only [t48725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84704_ok,t84705_ok,t84706_ok,t84707_ok,t84708_ok]
  decide +kernel
def t48724 : CertTree := (.branch false t84699 [(2,t84700),(4,t84701),(6,t84702),(8,t84703)])
theorem t48724_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,0,8,0,6,3] [] [] t48724 = true := by
  dsimp only [t48724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84699_ok,t84700_ok,t84701_ok,t84702_ok,t84703_ok]
  decide +kernel
def t48723 : CertTree := (.branch false t84694 [(2,t84695),(4,t84696),(7,t84697),(8,t84698)])
theorem t48723_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,8,0,0,6,3] [] [] t48723 = true := by
  dsimp only [t48723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84694_ok,t84695_ok,t84696_ok,t84697_ok,t84698_ok]
  decide +kernel
def t25043 : CertTree := (.advance 9 11 t48736)
theorem t25043_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,0,8,7,6,3] [] [] t25043 = true := by
  dsimp only [t25043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48736_ok]
  decide +kernel
def t25042 : CertTree := (.advance 9 11 t48735)
theorem t25042_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,8,0,7,6,3] [] [] t25042 = true := by
  dsimp only [t25042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48735_ok]
  decide +kernel
def t25041 : CertTree := (.advance 9 11 t48734)
theorem t25041_ok : checkTreeNode 12 85 9 [1,4,0,2,0,8,0,0,7,6,3] [] [] t25041 = true := by
  dsimp only [t25041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48734_ok]
  decide +kernel
def t25040 : CertTree := (.dual 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] [])
theorem t25040_ok : checkTreeNode 12 85 9 [1,4,0,2,8,0,0,0,7,6,3] [] [] t25040 = true := by
  decide +kernel
def t25039 : CertTree := (.conflictDup 0 3 8 10)
theorem t25039_ok : checkTreeNode 12 85 9 [1,4,8,2,0,0,0,0,7,6,3] [] [] t25039 = true := by
  decide +kernel
def t25038 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t25038_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,0,0,7,6,3] [8] [] t25038 = true := by
  decide +kernel
def t25037 : CertTree := (.advance 9 11 t48733)
theorem t25037_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,0,7,8,6,3] [] [] t25037 = true := by
  dsimp only [t25037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48733_ok]
  decide +kernel
def t25036 : CertTree := (.advance 9 11 t48732)
theorem t25036_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,8,7,0,6,3] [] [] t25036 = true := by
  dsimp only [t25036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48732_ok]
  decide +kernel
def t25035 : CertTree := (.advance 9 11 t48731)
theorem t25035_ok : checkTreeNode 12 85 9 [1,4,0,2,0,8,0,7,0,6,3] [] [] t25035 = true := by
  dsimp only [t25035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48731_ok]
  decide +kernel
def t25034 : CertTree := (.advance 9 11 t48730)
theorem t25034_ok : checkTreeNode 12 85 9 [1,4,0,2,8,0,0,7,0,6,3] [] [] t25034 = true := by
  dsimp only [t25034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48730_ok]
  decide +kernel
def t25033 : CertTree := (.dual 10003 [(1429,p 0x2e5a504d13c62902946),(1428,p 0x79a294a)] [])
theorem t25033_ok : checkTreeNode 12 85 9 [1,4,8,2,0,0,0,7,0,6,3] [] [] t25033 = true := by
  decide +kernel
def t25032 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t25032_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,0,7,0,6,3] [8] [] t25032 = true := by
  decide +kernel
def t25031 : CertTree := (.advance 9 11 t48729)
theorem t25031_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,7,0,8,6,3] [] [] t25031 = true := by
  dsimp only [t25031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48729_ok]
  decide +kernel
def t25030 : CertTree := (.advance 9 11 t48728)
theorem t25030_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,7,8,0,6,3] [] [] t25030 = true := by
  dsimp only [t25030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48728_ok]
  decide +kernel
def t25029 : CertTree := (.advance 9 11 t48727)
theorem t25029_ok : checkTreeNode 12 85 9 [1,4,0,2,0,8,7,0,0,6,3] [] [] t25029 = true := by
  dsimp only [t25029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48727_ok]
  decide +kernel
def t25028 : CertTree := (.advance 9 11 t48726)
theorem t25028_ok : checkTreeNode 12 85 9 [1,4,0,2,8,0,7,0,0,6,3] [] [] t25028 = true := by
  dsimp only [t25028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48726_ok]
  decide +kernel
def t25027 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t25027_ok : checkTreeNode 12 85 9 [1,4,8,2,0,0,7,0,0,6,3] [] [] t25027 = true := by
  decide +kernel
def t25026 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t25026_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,7,0,0,6,3] [8] [] t25026 = true := by
  decide +kernel
def t25025 : CertTree := (.advance 9 11 t48725)
theorem t25025_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,0,0,8,6,3] [] [] t25025 = true := by
  dsimp only [t25025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48725_ok]
  decide +kernel
def t25024 : CertTree := (.advance 9 11 t48724)
theorem t25024_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,0,8,0,6,3] [] [] t25024 = true := by
  dsimp only [t25024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48724_ok]
  decide +kernel
def t25023 : CertTree := (.advance 9 11 t48723)
theorem t25023_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,8,0,0,6,3] [] [] t25023 = true := by
  dsimp only [t25023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48723_ok]
  decide +kernel
def t25022 : CertTree := (.dual 10 [(1,p 0xbae990730739439c834518828c2),(3,p 0x9a239ce)] [])
theorem t25022_ok : checkTreeNode 12 85 9 [1,4,0,2,8,7,0,0,0,6,3] [] [] t25022 = true := by
  decide +kernel
def t25021 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t25021_ok : checkTreeNode 12 85 9 [1,4,8,2,0,7,0,0,0,6,3] [] [] t25021 = true := by
  decide +kernel
def t25020 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t25020_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,0,0,0,6,3] [8] [] t25020 = true := by
  decide +kernel
def t12160 : CertTree := (.branch false t25038 [(2,t25039),(4,t25040),(5,t25041),(6,t25042),(7,t25043)])
theorem t12160_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,0,0,7,6,3] [] [] t12160 = true := by
  dsimp only [t12160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25038_ok,t25039_ok,t25040_ok,t25041_ok,t25042_ok,t25043_ok]
  decide +kernel
def t12159 : CertTree := (.branch false t25032 [(2,t25033),(4,t25034),(5,t25035),(6,t25036),(8,t25037)])
theorem t12159_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,0,7,0,6,3] [] [] t12159 = true := by
  dsimp only [t12159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25032_ok,t25033_ok,t25034_ok,t25035_ok,t25036_ok,t25037_ok]
  decide +kernel
def t12158 : CertTree := (.branch false t25026 [(2,t25027),(4,t25028),(5,t25029),(7,t25030),(8,t25031)])
theorem t12158_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,7,0,0,6,3] [] [] t12158 = true := by
  dsimp only [t12158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25026_ok,t25027_ok,t25028_ok,t25029_ok,t25030_ok,t25031_ok]
  decide +kernel
def t12157 : CertTree := (.branch false t25020 [(2,t25021),(4,t25022),(6,t25023),(7,t25024),(8,t25025)])
theorem t12157_ok : checkTreeNode 12 85 8 [1,4,0,2,0,7,0,0,0,6,3] [] [] t12157 = true := by
  dsimp only [t12157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25020_ok,t25021_ok,t25022_ok,t25023_ok,t25024_ok,t25025_ok]
  decide +kernel
def t12156 : CertTree := (.conflictDup 3 5 9 11)
theorem t12156_ok : checkTreeNode 12 85 8 [1,4,0,2,7,0,0,0,0,6,3] [] [] t12156 = true := by
  decide +kernel
def t12155 : CertTree := (.conflictDup 2 4 9 11)
theorem t12155_ok : checkTreeNode 12 85 8 [1,4,7,2,0,0,0,0,0,6,3] [] [] t12155 = true := by
  decide +kernel
def t12154 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t12154_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,0,0,0,6,3] [7] [] t12154 = true := by
  decide +kernel
def t5244 : CertTree := (.dual 5001 [(78,p 0x5d75d74c8314418834518828c2),(469,p 0x5d75d344731439882c518828c2),(781,p 0xba689e318c)] [])
theorem t5244_ok : checkTreeNode 12 85 7 [1,3,0,6,2,0,0,0,0,0,5] [] [] t5244 = true := by
  decide +kernel
def t5243 : CertTree := (.dual 10001 [(909,p 0x5d75d344831468a41852082902),(455,p 0x175d344f1cc5162906),(909,p 0x2e9a279a318a),(454,p 0x2e9a239ce),(455,p 0x94a439ce)] [])
theorem t5243_ok : checkTreeNode 12 85 7 [1,3,6,0,2,0,0,0,0,0,5] [] [] t5243 = true := by
  decide +kernel
def t5242 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t5242_ok : checkTreeNode 12 85 7 [1,3,0,0,2,0,0,0,0,0,5] [6] [] t5242 = true := by
  decide +kernel
def t5108 : CertTree := (.branch false t12154 [(2,t12155),(4,t12156),(5,t12157),(6,t12158),(7,t12159),(8,t12160)])
theorem t5108_ok : checkTreeNode 12 85 7 [1,4,0,2,0,0,0,0,0,6,3] [] [] t5108 = true := by
  dsimp only [t5108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12154_ok,t12155_ok,t12156_ok,t12157_ok,t12158_ok,t12159_ok,t12160_ok]
  decide +kernel
end Pure12L85
