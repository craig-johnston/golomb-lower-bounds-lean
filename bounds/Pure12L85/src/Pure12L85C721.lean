import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210854 : CertTree := (.conflictDup 3 6 6 9)
theorem t210854_ok : checkTreeNode 12 85 17 [4,1,0,10,8,7,6,16,3,9,2] [] [] t210854 = true := by
  decide +kernel
def t210853 : CertTree := (.conflictDup 0 3 4 7)
theorem t210853_ok : checkTreeNode 12 85 17 [4,1,16,10,8,7,6,0,3,9,2] [] [] t210853 = true := by
  decide +kernel
def t210852 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210852_ok : checkTreeNode 12 85 17 [4,1,0,10,8,7,6,0,3,9,2] [16] [] t210852 = true := by
  decide +kernel
def t210079 : CertTree := (.branch false t210852 [(2,t210853),(7,t210854)])
theorem t210079_ok : checkTreeNode 12 85 16 [4,1,0,10,8,7,6,0,3,9,2] [] [] t210079 = true := by
  dsimp only [t210079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210852_ok,t210853_ok,t210854_ok]
  decide +kernel
def t210078 : CertTree := (.conflictDup 3 5 7 9)
theorem t210078_ok : checkTreeNode 12 85 16 [4,1,0,8,10,7,6,15,3,9,2] [] [] t210078 = true := by
  decide +kernel
def t210077 : CertTree := (.conflictDup 2 4 4 7)
theorem t210077_ok : checkTreeNode 12 85 16 [4,1,15,8,10,7,6,0,3,9,2] [] [] t210077 = true := by
  decide +kernel
def t210076 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210076_ok : checkTreeNode 12 85 16 [4,1,0,8,10,7,6,0,3,9,2] [15] [] t210076 = true := by
  decide +kernel
def t207635 : CertTree := (.advance 4 6 t210079)
theorem t207635_ok : checkTreeNode 12 85 15 [4,1,0,10,8,7,6,0,3,9,2] [] [] t207635 = true := by
  dsimp only [t207635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210079_ok]
  decide +kernel
def t207634 : CertTree := (.branch false t210076 [(2,t210077),(7,t210078)])
theorem t207634_ok : checkTreeNode 12 85 15 [4,1,0,8,10,7,6,0,3,9,2] [] [] t207634 = true := by
  dsimp only [t207634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210076_ok,t210077_ok,t210078_ok]
  decide +kernel
def t207633 : CertTree := (.conflictDup 4 7 7 10)
theorem t207633_ok : checkTreeNode 12 85 15 [4,1,0,9,7,12,6,14,3,8,2] [] [] t207633 = true := by
  decide +kernel
def t207632 : CertTree := (.conflictDup 0 3 4 6)
theorem t207632_ok : checkTreeNode 12 85 15 [4,1,14,9,7,12,6,0,3,8,2] [] [] t207632 = true := by
  decide +kernel
def t207631 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207631_ok : checkTreeNode 12 85 15 [4,1,0,9,7,12,6,0,3,8,2] [14] [] t207631 = true := by
  decide +kernel
def t207630 : CertTree := (.conflictDup 4 7 7 11)
theorem t207630_ok : checkTreeNode 12 85 15 [4,1,0,7,12,9,6,14,3,8,2] [] [] t207630 = true := by
  decide +kernel
def t207629 : CertTree := (.conflictDup 1 3 5 7)
theorem t207629_ok : checkTreeNode 12 85 15 [4,1,14,7,12,9,6,0,3,8,2] [] [] t207629 = true := by
  decide +kernel
def t207628 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207628_ok : checkTreeNode 12 85 15 [4,1,0,7,12,9,6,0,3,8,2] [14] [] t207628 = true := by
  decide +kernel
def t207627 : CertTree := (.conflictDup 4 7 7 11)
theorem t207627_ok : checkTreeNode 12 85 15 [4,1,0,7,9,12,6,14,3,8,2] [] [] t207627 = true := by
  decide +kernel
def t207626 : CertTree := (.conflictDup 2 4 4 6)
theorem t207626_ok : checkTreeNode 12 85 15 [4,1,14,7,9,12,6,0,3,8,2] [] [] t207626 = true := by
  decide +kernel
def t207625 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207625_ok : checkTreeNode 12 85 15 [4,1,0,7,9,12,6,0,3,8,2] [14] [] t207625 = true := by
  decide +kernel
def t200775 : CertTree := (.advance 8 11 t207635)
theorem t200775_ok : checkTreeNode 12 85 14 [4,1,0,10,8,7,6,0,3,9,2] [] [] t200775 = true := by
  dsimp only [t200775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207635_ok]
  decide +kernel
def t200774 : CertTree := (.advance 8 11 t207634)
theorem t200774_ok : checkTreeNode 12 85 14 [4,1,0,8,10,7,6,0,3,9,2] [] [] t200774 = true := by
  dsimp only [t200774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207634_ok]
  decide +kernel
def t200773 : CertTree := (.branch false t207631 [(2,t207632),(7,t207633)])
theorem t200773_ok : checkTreeNode 12 85 14 [4,1,0,9,7,12,6,0,3,8,2] [] [] t200773 = true := by
  dsimp only [t200773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207631_ok,t207632_ok,t207633_ok]
  decide +kernel
def t200772 : CertTree := (.conflictDup 3 6 7 10)
theorem t200772_ok : checkTreeNode 12 85 14 [4,1,0,8,7,10,6,13,3,9,2] [] [] t200772 = true := by
  decide +kernel
def t200771 : CertTree := (.conflictDup 1 3 8 11)
theorem t200771_ok : checkTreeNode 12 85 14 [4,1,13,8,7,10,6,0,3,9,2] [] [] t200771 = true := by
  decide +kernel
def t200770 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200770_ok : checkTreeNode 12 85 14 [4,1,0,8,7,10,6,0,3,9,2] [13] [] t200770 = true := by
  decide +kernel
def t200769 : CertTree := (.branch false t207628 [(2,t207629),(7,t207630)])
theorem t200769_ok : checkTreeNode 12 85 14 [4,1,0,7,12,9,6,0,3,8,2] [] [] t200769 = true := by
  dsimp only [t200769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207628_ok,t207629_ok,t207630_ok]
  decide +kernel
def t200768 : CertTree := (.branch false t207625 [(2,t207626),(7,t207627)])
theorem t200768_ok : checkTreeNode 12 85 14 [4,1,0,7,9,12,6,0,3,8,2] [] [] t200768 = true := by
  dsimp only [t200768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207625_ok,t207626_ok,t207627_ok]
  decide +kernel
def t200767 : CertTree := (.conflictDup 3 6 7 10)
theorem t200767_ok : checkTreeNode 12 85 14 [4,1,0,7,8,10,6,13,3,9,2] [] [] t200767 = true := by
  decide +kernel
def t200766 : CertTree := (.conflictDup 1 3 8 11)
theorem t200766_ok : checkTreeNode 12 85 14 [4,1,13,7,8,10,6,0,3,9,2] [] [] t200766 = true := by
  decide +kernel
def t200765 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200765_ok : checkTreeNode 12 85 14 [4,1,0,7,8,10,6,0,3,9,2] [13] [] t200765 = true := by
  decide +kernel
def t184757 : CertTree := (.advance 5 7 t200775)
theorem t184757_ok : checkTreeNode 12 85 13 [4,1,0,10,8,7,6,0,3,9,2] [] [] t184757 = true := by
  dsimp only [t184757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200775_ok]
  decide +kernel
def t184756 : CertTree := (.advance 5 7 t200774)
theorem t184756_ok : checkTreeNode 12 85 13 [4,1,0,8,10,7,6,0,3,9,2] [] [] t184756 = true := by
  dsimp only [t184756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200774_ok]
  decide +kernel
def t184755 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t184755_ok : checkTreeNode 12 85 13 [4,1,0,9,7,0,6,12,3,8,2] [] [] t184755 = true := by
  decide +kernel
def t184754 : CertTree := (.advance 8 11 t200773)
theorem t184754_ok : checkTreeNode 12 85 13 [4,1,0,9,7,12,6,0,3,8,2] [] [] t184754 = true := by
  dsimp only [t184754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200773_ok]
  decide +kernel
def t184753 : CertTree := (.conflictDup 1 3 8 11)
theorem t184753_ok : checkTreeNode 12 85 13 [4,1,12,9,7,0,6,0,3,8,2] [] [] t184753 = true := by
  decide +kernel
def t184752 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t184752_ok : checkTreeNode 12 85 13 [4,1,0,9,7,0,6,0,3,8,2] [12] [] t184752 = true := by
  decide +kernel
def t184751 : CertTree := (.branch false t200770 [(2,t200771),(7,t200772)])
theorem t184751_ok : checkTreeNode 12 85 13 [4,1,0,8,7,10,6,0,3,9,2] [] [] t184751 = true := by
  dsimp only [t184751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200770_ok,t200771_ok,t200772_ok]
  decide +kernel
def t184750 : CertTree := (.conflictDup 5 7 7 9)
theorem t184750_ok : checkTreeNode 12 85 13 [4,1,0,7,0,9,6,12,3,8,2] [] [] t184750 = true := by
  decide +kernel
def t184749 : CertTree := (.advance 8 11 t200769)
theorem t184749_ok : checkTreeNode 12 85 13 [4,1,0,7,12,9,6,0,3,8,2] [] [] t184749 = true := by
  dsimp only [t184749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200769_ok]
  decide +kernel
def t184748 : CertTree := (.conflictDup 1 3 8 11)
theorem t184748_ok : checkTreeNode 12 85 13 [4,1,12,7,0,9,6,0,3,8,2] [] [] t184748 = true := by
  decide +kernel
def t184747 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184747_ok : checkTreeNode 12 85 13 [4,1,0,7,0,9,6,0,3,8,2] [12] [] t184747 = true := by
  decide +kernel
def t184746 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t184746_ok : checkTreeNode 12 85 13 [4,1,0,7,9,0,6,12,3,8,2] [] [] t184746 = true := by
  decide +kernel
def t184745 : CertTree := (.advance 8 11 t200768)
theorem t184745_ok : checkTreeNode 12 85 13 [4,1,0,7,9,12,6,0,3,8,2] [] [] t184745 = true := by
  dsimp only [t184745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200768_ok]
  decide +kernel
def t184744 : CertTree := (.conflictDup 1 3 8 11)
theorem t184744_ok : checkTreeNode 12 85 13 [4,1,12,7,9,0,6,0,3,8,2] [] [] t184744 = true := by
  decide +kernel
def t184743 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t184743_ok : checkTreeNode 12 85 13 [4,1,0,7,9,0,6,0,3,8,2] [12] [] t184743 = true := by
  decide +kernel
def t184742 : CertTree := (.branch false t200765 [(2,t200766),(7,t200767)])
theorem t184742_ok : checkTreeNode 12 85 13 [4,1,0,7,8,10,6,0,3,9,2] [] [] t184742 = true := by
  dsimp only [t184742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200765_ok,t200766_ok,t200767_ok]
  decide +kernel
def t155377 : CertTree := (.advance 8 10 t184757)
theorem t155377_ok : checkTreeNode 12 85 12 [4,1,0,10,8,7,6,0,3,9,2] [] [] t155377 = true := by
  dsimp only [t155377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184757_ok]
  decide +kernel
def t155376 : CertTree := (.advance 8 10 t184756)
theorem t155376_ok : checkTreeNode 12 85 12 [4,1,0,8,10,7,6,0,3,9,2] [] [] t155376 = true := by
  dsimp only [t155376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184756_ok]
  decide +kernel
def t155375 : CertTree := (.branch false t184752 [(2,t184753),(5,t184754),(7,t184755)])
theorem t155375_ok : checkTreeNode 12 85 12 [4,1,0,9,7,0,6,0,3,8,2] [] [] t155375 = true := by
  dsimp only [t155375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184752_ok,t184753_ok,t184754_ok,t184755_ok]
  decide +kernel
def t155374 : CertTree := (.advance 8 10 t184751)
theorem t155374_ok : checkTreeNode 12 85 12 [4,1,0,8,7,10,6,0,3,9,2] [] [] t155374 = true := by
  dsimp only [t155374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184751_ok]
  decide +kernel
def t155373 : CertTree := (.branch false t184747 [(2,t184748),(4,t184749),(7,t184750)])
theorem t155373_ok : checkTreeNode 12 85 12 [4,1,0,7,0,9,6,0,3,8,2] [] [] t155373 = true := by
  dsimp only [t155373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184747_ok,t184748_ok,t184749_ok,t184750_ok]
  decide +kernel
def t155372 : CertTree := (.branch false t184743 [(2,t184744),(5,t184745),(7,t184746)])
theorem t155372_ok : checkTreeNode 12 85 12 [4,1,0,7,9,0,6,0,3,8,2] [] [] t155372 = true := by
  dsimp only [t155372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184743_ok,t184744_ok,t184745_ok,t184746_ok]
  decide +kernel
def t155371 : CertTree := (.conflictDup 3 6 7 10)
theorem t155371_ok : checkTreeNode 12 85 12 [4,1,0,7,9,8,6,11,3,10,2] [] [] t155371 = true := by
  decide +kernel
def t155370 : CertTree := (.conflictDup 1 3 9 11)
theorem t155370_ok : checkTreeNode 12 85 12 [4,1,11,7,9,8,6,0,3,10,2] [] [] t155370 = true := by
  decide +kernel
def t155369 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t155369_ok : checkTreeNode 12 85 12 [4,1,0,7,9,8,6,0,3,10,2] [11] [] t155369 = true := by
  decide +kernel
def t155368 : CertTree := (.advance 8 10 t184742)
theorem t155368_ok : checkTreeNode 12 85 12 [4,1,0,7,8,10,6,0,3,9,2] [] [] t155368 = true := by
  dsimp only [t155368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184742_ok]
  decide +kernel
def t115375 : CertTree := (.conflictDup 5 7 7 9)
theorem t115375_ok : checkTreeNode 12 85 11 [4,1,0,0,8,7,6,10,3,9,2] [] [] t115375 = true := by
  decide +kernel
def t115374 : CertTree := (.advance 9 11 t155377)
theorem t115374_ok : checkTreeNode 12 85 11 [4,1,0,10,8,7,6,0,3,9,2] [] [] t115374 = true := by
  dsimp only [t115374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155377_ok]
  decide +kernel
def t115373 : CertTree := (.conflictDup 1 3 9 11)
theorem t115373_ok : checkTreeNode 12 85 11 [4,1,10,0,8,7,6,0,3,9,2] [] [] t115373 = true := by
  decide +kernel
def t115372 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t115372_ok : checkTreeNode 12 85 11 [4,1,0,0,8,7,6,0,3,9,2] [10] [] t115372 = true := by
  decide +kernel
def t115371 : CertTree := (.conflictDup 4 6 8 11)
theorem t115371_ok : checkTreeNode 12 85 11 [4,1,0,9,8,7,6,0,3,10,2] [] [] t115371 = true := by
  decide +kernel
def t115370 : CertTree := (.conflictDup 5 7 7 9)
theorem t115370_ok : checkTreeNode 12 85 11 [4,1,0,9,8,7,6,10,3,0,2] [] [] t115370 = true := by
  decide +kernel
def t115369 : CertTree := (.conflictDup 0 3 4 6)
theorem t115369_ok : checkTreeNode 12 85 11 [4,1,10,9,8,7,6,0,3,0,2] [] [] t115369 = true := by
  decide +kernel
def t115368 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t115368_ok : checkTreeNode 12 85 11 [4,1,0,9,8,7,6,0,3,0,2] [10] [] t115368 = true := by
  decide +kernel
def t115367 : CertTree := (.conflictDup 5 7 7 9)
theorem t115367_ok : checkTreeNode 12 85 11 [4,1,0,8,0,7,6,10,3,9,2] [] [] t115367 = true := by
  decide +kernel
def t115366 : CertTree := (.advance 9 11 t155376)
theorem t115366_ok : checkTreeNode 12 85 11 [4,1,0,8,10,7,6,0,3,9,2] [] [] t115366 = true := by
  dsimp only [t115366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155376_ok]
  decide +kernel
def t115365 : CertTree := (.conflictDup 1 3 9 11)
theorem t115365_ok : checkTreeNode 12 85 11 [4,1,10,8,0,7,6,0,3,9,2] [] [] t115365 = true := by
  decide +kernel
def t115364 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t115364_ok : checkTreeNode 12 85 11 [4,1,0,8,0,7,6,0,3,9,2] [10] [] t115364 = true := by
  decide +kernel
def t115363 : CertTree := (.conflictDup 5 7 8 10)
theorem t115363_ok : checkTreeNode 12 85 11 [4,1,0,8,9,7,6,0,3,10,2] [] [] t115363 = true := by
  decide +kernel
def t115362 : CertTree := (.conflictDup 5 7 7 9)
theorem t115362_ok : checkTreeNode 12 85 11 [4,1,0,8,9,7,6,10,3,0,2] [] [] t115362 = true := by
  decide +kernel
def t115361 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t115361_ok : checkTreeNode 12 85 11 [4,1,10,8,9,7,6,0,3,0,2] [] [] t115361 = true := by
  decide +kernel
def t115360 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t115360_ok : checkTreeNode 12 85 11 [4,1,0,8,9,7,6,0,3,0,2] [10] [] t115360 = true := by
  decide +kernel
def t115359 : CertTree := (.advance 8 10 t155375)
theorem t115359_ok : checkTreeNode 12 85 11 [4,1,0,9,7,0,6,0,3,8,2] [] [] t115359 = true := by
  dsimp only [t115359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155375_ok]
  decide +kernel
def t115358 : CertTree := (.conflictDup 4 6 8 11)
theorem t115358_ok : checkTreeNode 12 85 11 [4,1,0,9,7,8,6,0,3,10,2] [] [] t115358 = true := by
  decide +kernel
def t115357 : CertTree := (.conflictDup 3 5 6 8)
theorem t115357_ok : checkTreeNode 12 85 11 [4,1,0,9,7,8,6,10,3,0,2] [] [] t115357 = true := by
  decide +kernel
def t115356 : CertTree := (.conflictDup 0 3 4 6)
theorem t115356_ok : checkTreeNode 12 85 11 [4,1,10,9,7,8,6,0,3,0,2] [] [] t115356 = true := by
  decide +kernel
def t115355 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t115355_ok : checkTreeNode 12 85 11 [4,1,0,9,7,8,6,0,3,0,2] [10] [] t115355 = true := by
  decide +kernel
def t115354 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t115354_ok : checkTreeNode 12 85 11 [4,1,0,8,7,0,6,10,3,9,2] [] [] t115354 = true := by
  decide +kernel
def t115353 : CertTree := (.advance 9 11 t155374)
theorem t115353_ok : checkTreeNode 12 85 11 [4,1,0,8,7,10,6,0,3,9,2] [] [] t115353 = true := by
  dsimp only [t115353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155374_ok]
  decide +kernel
def t115352 : CertTree := (.conflictDup 1 3 9 11)
theorem t115352_ok : checkTreeNode 12 85 11 [4,1,10,8,7,0,6,0,3,9,2] [] [] t115352 = true := by
  decide +kernel
def t115351 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t115351_ok : checkTreeNode 12 85 11 [4,1,0,8,7,0,6,0,3,9,2] [10] [] t115351 = true := by
  decide +kernel
def t115350 : CertTree := (.advance 8 10 t155373)
theorem t115350_ok : checkTreeNode 12 85 11 [4,1,0,7,0,9,6,0,3,8,2] [] [] t115350 = true := by
  dsimp only [t115350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155373_ok]
  decide +kernel
def t115349 : CertTree := (.advance 8 10 t155372)
theorem t115349_ok : checkTreeNode 12 85 11 [4,1,0,7,9,0,6,0,3,8,2] [] [] t115349 = true := by
  dsimp only [t115349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155372_ok]
  decide +kernel
def t115348 : CertTree := (.branch false t155369 [(2,t155370),(7,t155371)])
theorem t115348_ok : checkTreeNode 12 85 11 [4,1,0,7,9,8,6,0,3,10,2] [] [] t115348 = true := by
  dsimp only [t115348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155369_ok,t155370_ok,t155371_ok]
  decide +kernel
def t115347 : CertTree := (.conflictDup 3 5 6 8)
theorem t115347_ok : checkTreeNode 12 85 11 [4,1,0,7,9,8,6,10,3,0,2] [] [] t115347 = true := by
  decide +kernel
def t115346 : CertTree := (.conflictDup 2 4 4 6)
theorem t115346_ok : checkTreeNode 12 85 11 [4,1,10,7,9,8,6,0,3,0,2] [] [] t115346 = true := by
  decide +kernel
def t115345 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t115345_ok : checkTreeNode 12 85 11 [4,1,0,7,9,8,6,0,3,0,2] [10] [] t115345 = true := by
  decide +kernel
def t115344 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t115344_ok : checkTreeNode 12 85 11 [4,1,0,7,8,0,6,10,3,9,2] [] [] t115344 = true := by
  decide +kernel
def t115343 : CertTree := (.advance 9 11 t155368)
theorem t115343_ok : checkTreeNode 12 85 11 [4,1,0,7,8,10,6,0,3,9,2] [] [] t115343 = true := by
  dsimp only [t115343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155368_ok]
  decide +kernel
def t115342 : CertTree := (.conflictDup 1 3 9 11)
theorem t115342_ok : checkTreeNode 12 85 11 [4,1,10,7,8,0,6,0,3,9,2] [] [] t115342 = true := by
  decide +kernel
def t115341 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t115341_ok : checkTreeNode 12 85 11 [4,1,0,7,8,0,6,0,3,9,2] [10] [] t115341 = true := by
  decide +kernel
def t76151 : CertTree := (.branch false t115372 [(2,t115373),(3,t115374),(7,t115375)])
theorem t76151_ok : checkTreeNode 12 85 10 [4,1,0,0,8,7,6,0,3,9,2] [] [] t76151 = true := by
  dsimp only [t76151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115372_ok,t115373_ok,t115374_ok,t115375_ok]
  decide +kernel
def t76150 : CertTree := (.conflictDup 4 6 6 8)
theorem t76150_ok : checkTreeNode 12 85 10 [4,1,0,0,8,7,6,9,3,0,2] [] [] t76150 = true := by
  decide +kernel
def t76149 : CertTree := (.branch false t115368 [(2,t115369),(7,t115370),(9,t115371)])
theorem t76149_ok : checkTreeNode 12 85 10 [4,1,0,9,8,7,6,0,3,0,2] [] [] t76149 = true := by
  dsimp only [t76149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115368_ok,t115369_ok,t115370_ok,t115371_ok]
  decide +kernel
def t76148 : CertTree := (.dual 4 [(1,p 0x172d49264a0e2c420c2104)] [])
theorem t76148_ok : checkTreeNode 12 85 10 [4,1,9,0,8,7,6,0,3,0,2] [] [] t76148 = true := by
  decide +kernel
def t76147 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t76147_ok : checkTreeNode 12 85 10 [4,1,0,0,8,7,6,0,3,0,2] [9] [] t76147 = true := by
  decide +kernel
def t76146 : CertTree := (.branch false t115364 [(2,t115365),(4,t115366),(7,t115367)])
theorem t76146_ok : checkTreeNode 12 85 10 [4,1,0,8,0,7,6,0,3,9,2] [] [] t76146 = true := by
  dsimp only [t76146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115364_ok,t115365_ok,t115366_ok,t115367_ok]
  decide +kernel
def t76145 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t76145_ok : checkTreeNode 12 85 10 [4,1,0,8,0,7,6,9,3,0,2] [] [] t76145 = true := by
  decide +kernel
def t76144 : CertTree := (.branch false t115360 [(2,t115361),(7,t115362),(9,t115363)])
theorem t76144_ok : checkTreeNode 12 85 10 [4,1,0,8,9,7,6,0,3,0,2] [] [] t76144 = true := by
  dsimp only [t76144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115360_ok,t115361_ok,t115362_ok,t115363_ok]
  decide +kernel
def t76143 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t76143_ok : checkTreeNode 12 85 10 [4,1,9,8,0,7,6,0,3,0,2] [] [] t76143 = true := by
  decide +kernel
def t76142 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t76142_ok : checkTreeNode 12 85 10 [4,1,0,8,0,7,6,0,3,0,2] [9] [] t76142 = true := by
  decide +kernel
def t76141 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t76141_ok : checkTreeNode 12 85 10 [4,1,0,0,7,0,6,9,3,8,2] [] [] t76141 = true := by
  decide +kernel
def t76140 : CertTree := (.dual 2 [(1,p 0x942058e18c4)] [])
theorem t76140_ok : checkTreeNode 12 85 10 [4,1,0,0,7,9,6,0,3,8,2] [] [] t76140 = true := by
  decide +kernel
def t76139 : CertTree := (.advance 9 11 t115359)
theorem t76139_ok : checkTreeNode 12 85 10 [4,1,0,9,7,0,6,0,3,8,2] [] [] t76139 = true := by
  dsimp only [t76139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115359_ok]
  decide +kernel
def t76138 : CertTree := (.conflictDup 1 3 9 11)
theorem t76138_ok : checkTreeNode 12 85 10 [4,1,9,0,7,0,6,0,3,8,2] [] [] t76138 = true := by
  decide +kernel
def t76137 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t76137_ok : checkTreeNode 12 85 10 [4,1,0,0,7,0,6,0,3,8,2] [9] [] t76137 = true := by
  decide +kernel
def t76136 : CertTree := (.conflictDup 5 7 8 11)
theorem t76136_ok : checkTreeNode 12 85 10 [4,1,0,0,7,8,6,0,3,9,2] [] [] t76136 = true := by
  decide +kernel
def t76135 : CertTree := (.conflictDup 4 6 6 8)
theorem t76135_ok : checkTreeNode 12 85 10 [4,1,0,0,7,8,6,9,3,0,2] [] [] t76135 = true := by
  decide +kernel
def t76134 : CertTree := (.branch false t115355 [(2,t115356),(7,t115357),(9,t115358)])
theorem t76134_ok : checkTreeNode 12 85 10 [4,1,0,9,7,8,6,0,3,0,2] [] [] t76134 = true := by
  dsimp only [t76134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115355_ok,t115356_ok,t115357_ok,t115358_ok]
  decide +kernel
def t76133 : CertTree := (.conflictDup 0 3 5 7)
theorem t76133_ok : checkTreeNode 12 85 10 [4,1,9,0,7,8,6,0,3,0,2] [] [] t76133 = true := by
  decide +kernel
def t76132 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t76132_ok : checkTreeNode 12 85 10 [4,1,0,0,7,8,6,0,3,0,2] [9] [] t76132 = true := by
  decide +kernel
def t76131 : CertTree := (.branch false t115351 [(2,t115352),(5,t115353),(7,t115354)])
theorem t76131_ok : checkTreeNode 12 85 10 [4,1,0,8,7,0,6,0,3,9,2] [] [] t76131 = true := by
  dsimp only [t76131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115351_ok,t115352_ok,t115353_ok,t115354_ok]
  decide +kernel
def t76130 : CertTree := (.conflictDup 3 5 6 8)
theorem t76130_ok : checkTreeNode 12 85 10 [4,1,0,8,7,0,6,9,3,0,2] [] [] t76130 = true := by
  decide +kernel
def t76129 : CertTree := (.conflictDup 3 5 5 7)
theorem t76129_ok : checkTreeNode 12 85 10 [4,1,0,8,7,9,6,0,3,0,2] [] [] t76129 = true := by
  decide +kernel
def t76128 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t76128_ok : checkTreeNode 12 85 10 [4,1,9,8,7,0,6,0,3,0,2] [] [] t76128 = true := by
  decide +kernel
def t76127 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t76127_ok : checkTreeNode 12 85 10 [4,1,0,8,7,0,6,0,3,0,2] [9] [] t76127 = true := by
  decide +kernel
def t76126 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76126_ok : checkTreeNode 12 85 10 [4,1,0,7,0,0,6,9,3,8,2] [] [] t76126 = true := by
  decide +kernel
def t76125 : CertTree := (.advance 9 11 t115350)
theorem t76125_ok : checkTreeNode 12 85 10 [4,1,0,7,0,9,6,0,3,8,2] [] [] t76125 = true := by
  dsimp only [t76125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115350_ok]
  decide +kernel
def t76124 : CertTree := (.advance 9 11 t115349)
theorem t76124_ok : checkTreeNode 12 85 10 [4,1,0,7,9,0,6,0,3,8,2] [] [] t76124 = true := by
  dsimp only [t76124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115349_ok]
  decide +kernel
def t76123 : CertTree := (.conflictDup 1 3 9 11)
theorem t76123_ok : checkTreeNode 12 85 10 [4,1,9,7,0,0,6,0,3,8,2] [] [] t76123 = true := by
  decide +kernel
def t76122 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t76122_ok : checkTreeNode 12 85 10 [4,1,0,7,0,0,6,0,3,8,2] [9] [] t76122 = true := by
  decide +kernel
def t76121 : CertTree := (.conflictDup 5 7 8 11)
theorem t76121_ok : checkTreeNode 12 85 10 [4,1,0,7,0,8,6,0,3,9,2] [] [] t76121 = true := by
  decide +kernel
def t76120 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t76120_ok : checkTreeNode 12 85 10 [4,1,0,7,0,8,6,9,3,0,2] [] [] t76120 = true := by
  decide +kernel
def t76119 : CertTree := (.branch false t115345 [(2,t115346),(7,t115347),(9,t115348)])
theorem t76119_ok : checkTreeNode 12 85 10 [4,1,0,7,9,8,6,0,3,0,2] [] [] t76119 = true := by
  dsimp only [t76119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115345_ok,t115346_ok,t115347_ok,t115348_ok]
  decide +kernel
def t76118 : CertTree := (.conflictDup 0 3 5 7)
theorem t76118_ok : checkTreeNode 12 85 10 [4,1,9,7,0,8,6,0,3,0,2] [] [] t76118 = true := by
  decide +kernel
def t76117 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t76117_ok : checkTreeNode 12 85 10 [4,1,0,7,0,8,6,0,3,0,2] [9] [] t76117 = true := by
  decide +kernel
def t76116 : CertTree := (.branch false t115341 [(2,t115342),(5,t115343),(7,t115344)])
theorem t76116_ok : checkTreeNode 12 85 10 [4,1,0,7,8,0,6,0,3,9,2] [] [] t76116 = true := by
  dsimp only [t76116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115341_ok,t115342_ok,t115343_ok,t115344_ok]
  decide +kernel
def t76115 : CertTree := (.conflictDup 3 5 6 8)
theorem t76115_ok : checkTreeNode 12 85 10 [4,1,0,7,8,0,6,9,3,0,2] [] [] t76115 = true := by
  decide +kernel
def t76114 : CertTree := (.conflictDup 3 5 5 7)
theorem t76114_ok : checkTreeNode 12 85 10 [4,1,0,7,8,9,6,0,3,0,2] [] [] t76114 = true := by
  decide +kernel
def t76113 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t76113_ok : checkTreeNode 12 85 10 [4,1,9,7,8,0,6,0,3,0,2] [] [] t76113 = true := by
  decide +kernel
def t76112 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t76112_ok : checkTreeNode 12 85 10 [4,1,0,7,8,0,6,0,3,0,2] [9] [] t76112 = true := by
  decide +kernel
def t41074 : CertTree := (.conflictDup 5 7 8 11)
theorem t41074_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,6,0,3,8,2] [] [] t41074 = true := by
  decide +kernel
def t41073 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t41073_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,6,8,3,0,2] [] [] t41073 = true := by
  decide +kernel
def t41072 : CertTree := (.branch false t76147 [(2,t76148),(3,t76149),(7,t76150),(9,t76151)])
theorem t41072_ok : checkTreeNode 12 85 9 [4,1,0,0,8,7,6,0,3,0,2] [] [] t41072 = true := by
  dsimp only [t41072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76147_ok,t76148_ok,t76149_ok,t76150_ok,t76151_ok]
  decide +kernel
def t41071 : CertTree := (.branch false t76142 [(2,t76143),(4,t76144),(7,t76145),(9,t76146)])
theorem t41071_ok : checkTreeNode 12 85 9 [4,1,0,8,0,7,6,0,3,0,2] [] [] t41071 = true := by
  dsimp only [t41071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76142_ok,t76143_ok,t76144_ok,t76145_ok,t76146_ok]
  decide +kernel
def t41070 : CertTree := (.conflictDup 0 3 5 7)
theorem t41070_ok : checkTreeNode 12 85 9 [4,1,8,0,0,7,6,0,3,0,2] [] [] t41070 = true := by
  decide +kernel
def t41069 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t41069_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,6,0,3,0,2] [8] [] t41069 = true := by
  decide +kernel
def t41068 : CertTree := (.branch false t76137 [(2,t76138),(3,t76139),(5,t76140),(7,t76141)])
theorem t41068_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,6,0,3,8,2] [] [] t41068 = true := by
  dsimp only [t41068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76137_ok,t76138_ok,t76139_ok,t76140_ok,t76141_ok]
  decide +kernel
def t41067 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t41067_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,6,8,3,0,2] [] [] t41067 = true := by
  decide +kernel
def t41066 : CertTree := (.branch false t76132 [(2,t76133),(3,t76134),(7,t76135),(9,t76136)])
theorem t41066_ok : checkTreeNode 12 85 9 [4,1,0,0,7,8,6,0,3,0,2] [] [] t41066 = true := by
  dsimp only [t41066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76132_ok,t76133_ok,t76134_ok,t76135_ok,t76136_ok]
  decide +kernel
def t41065 : CertTree := (.branch false t76127 [(2,t76128),(5,t76129),(7,t76130),(9,t76131)])
theorem t41065_ok : checkTreeNode 12 85 9 [4,1,0,8,7,0,6,0,3,0,2] [] [] t41065 = true := by
  dsimp only [t41065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76127_ok,t76128_ok,t76129_ok,t76130_ok,t76131_ok]
  decide +kernel
def t41064 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a2c420c2104)] [])
theorem t41064_ok : checkTreeNode 12 85 9 [4,1,8,0,7,0,6,0,3,0,2] [] [] t41064 = true := by
  decide +kernel
def t41063 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t41063_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,6,0,3,0,2] [8] [] t41063 = true := by
  decide +kernel
def t41062 : CertTree := (.branch false t76122 [(2,t76123),(4,t76124),(5,t76125),(7,t76126)])
theorem t41062_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,6,0,3,8,2] [] [] t41062 = true := by
  dsimp only [t41062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76122_ok,t76123_ok,t76124_ok,t76125_ok,t76126_ok]
  decide +kernel
def t41061 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t41061_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,6,8,3,0,2] [] [] t41061 = true := by
  decide +kernel
def t41060 : CertTree := (.branch false t76117 [(2,t76118),(4,t76119),(7,t76120),(9,t76121)])
theorem t41060_ok : checkTreeNode 12 85 9 [4,1,0,7,0,8,6,0,3,0,2] [] [] t41060 = true := by
  dsimp only [t41060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76117_ok,t76118_ok,t76119_ok,t76120_ok,t76121_ok]
  decide +kernel
def t41059 : CertTree := (.branch false t76112 [(2,t76113),(5,t76114),(7,t76115),(9,t76116)])
theorem t41059_ok : checkTreeNode 12 85 9 [4,1,0,7,8,0,6,0,3,0,2] [] [] t41059 = true := by
  dsimp only [t41059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76112_ok,t76113_ok,t76114_ok,t76115_ok,t76116_ok]
  decide +kernel
def t41058 : CertTree := (.dual 9998 [(222,p 0x172d492e5a0e4d11ca40c51852882942),(111,p 0x5cb524b9283913c72902946),(889,p 0x5cb524b9283913c62902946),(111,p 0x5cb524a92838f3c62902946),(389,p 0x5cb5247962948),(111,p 0xa528318c),(223,p 0x318c)] [])
theorem t41058_ok : checkTreeNode 12 85 9 [4,1,8,7,0,0,6,0,3,0,2] [] [] t41058 = true := by
  decide +kernel
def t41057 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t41057_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,6,0,3,0,2] [8] [] t41057 = true := by
  decide +kernel
def t20166 : CertTree := (.dual 10002 [(1429,p 0xb92838f3cb24418818c2),(1428,p 0x842069648e18c4),(2857,p 0x6962108)] [])
theorem t20166_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,6,0,3,7,2] [] [] t20166 = true := by
  decide +kernel
def t20165 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t20165_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,6,7,3,0,2] [] [] t20165 = true := by
  decide +kernel
def t20164 : CertTree := (.branch false t41069 [(2,t41070),(3,t41071),(4,t41072),(7,t41073),(9,t41074)])
theorem t20164_ok : checkTreeNode 12 85 8 [4,1,0,0,0,7,6,0,3,0,2] [] [] t20164 = true := by
  dsimp only [t20164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41069_ok,t41070_ok,t41071_ok,t41072_ok,t41073_ok,t41074_ok]
  decide +kernel
def t20163 : CertTree := (.branch false t41063 [(2,t41064),(3,t41065),(5,t41066),(7,t41067),(9,t41068)])
theorem t20163_ok : checkTreeNode 12 85 8 [4,1,0,0,7,0,6,0,3,0,2] [] [] t20163 = true := by
  dsimp only [t20163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41063_ok,t41064_ok,t41065_ok,t41066_ok,t41067_ok,t41068_ok]
  decide +kernel
def t20162 : CertTree := (.branch false t41057 [(2,t41058),(4,t41059),(5,t41060),(7,t41061),(9,t41062)])
theorem t20162_ok : checkTreeNode 12 85 8 [4,1,0,7,0,0,6,0,3,0,2] [] [] t20162 = true := by
  dsimp only [t20162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41057_ok,t41058_ok,t41059_ok,t41060_ok,t41061_ok,t41062_ok]
  decide +kernel
def t20161 : CertTree := (.dual 16 [(1,p 0x2e5a924c941c89e58841842082102),(2,p 0x2e5a924c941c79e58841842082102),(1,p 0x2e5a924c841c79a2108),(2,p 0x294a)] [])
theorem t20161_ok : checkTreeNode 12 85 8 [4,1,7,0,0,0,6,0,3,0,2] [] [] t20161 = true := by
  decide +kernel
def t20160 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t20160_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,6,0,3,0,2] [7] [] t20160 = true := by
  decide +kernel
def t9171 : CertTree := (.dual 48 [(2,p 0x5d75d344729068a310b),(1,p 0x5d74d13c62905883109),(2,p 0x5d74513c62904883109),(3,p 0x5d144f3452903863107),(1,p 0x89e68a5285),(15,p 0x3)] [])
theorem t9171_ok : checkTreeNode 12 85 7 [0,1,0,4,0,0,0,0,0,3,2] [6] [] t9171 = true := by
  decide +kernel
def t9166 : CertTree := (.dual 1 [(1,p 0x2279a59218c6)] [])
theorem t9166_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,0,0,3,6,2] [] [] t9166 = true := by
  decide +kernel
def t9165 : CertTree := (.dual 25 [(1,p 0x5cb5245a9055344d2c518820c2),(1,p 0x5cb5245a904d13cd2c418820c2),(2,p 0x5cb5245a904d134d24418818c2)] [])
theorem t9165_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,0,6,3,0,2] [] [] t9165 = true := by
  decide +kernel
def t9164 : CertTree := (.branch false t20160 [(2,t20161),(3,t20162),(4,t20163),(5,t20164),(7,t20165),(9,t20166)])
theorem t9164_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,6,0,3,0,2] [] [] t9164 = true := by
  dsimp only [t9164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20160_ok,t20161_ok,t20162_ok,t20163_ok,t20164_ok,t20165_ok,t20166_ok]
  decide +kernel
end Pure12L85
