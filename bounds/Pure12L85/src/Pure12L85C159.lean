import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202025 : CertTree := (.conflictDup 4 7 7 9)
theorem t202025_ok : checkTreeNode 12 85 15 [1,5,0,2,11,4,8,14,9,7,3] [] [] t202025 = true := by
  decide +kernel
def t202024 : CertTree := (.conflictDup 1 3 8 11)
theorem t202024_ok : checkTreeNode 12 85 15 [1,5,14,2,11,4,8,0,9,7,3] [] [] t202024 = true := by
  decide +kernel
def t202023 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202023_ok : checkTreeNode 12 85 15 [1,5,0,2,11,4,8,0,9,7,3] [14] [] t202023 = true := by
  decide +kernel
def t187659 : CertTree := (.branch false t202023 [(2,t202024),(7,t202025)])
theorem t187659_ok : checkTreeNode 12 85 14 [1,5,0,2,11,4,8,0,9,7,3] [] [] t187659 = true := by
  dsimp only [t187659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202023_ok,t202024_ok,t202025_ok]
  decide +kernel
def t160230 : CertTree := (.conflictDup 5 8 8 11)
theorem t160230_ok : checkTreeNode 12 85 13 [1,6,0,2,0,4,5,12,10,8,3] [] [] t160230 = true := by
  decide +kernel
def t160229 : CertTree := (.conflictDup 4 7 8 11)
theorem t160229_ok : checkTreeNode 12 85 13 [1,6,0,2,12,4,5,0,10,8,3] [] [] t160229 = true := by
  decide +kernel
def t160228 : CertTree := (.conflictDup 0 4 8 11)
theorem t160228_ok : checkTreeNode 12 85 13 [1,6,12,2,0,4,5,0,10,8,3] [] [] t160228 = true := by
  decide +kernel
def t160227 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t160227_ok : checkTreeNode 12 85 13 [1,6,0,2,0,4,5,0,10,8,3] [12] [] t160227 = true := by
  decide +kernel
def t160226 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t160226_ok : checkTreeNode 12 85 13 [1,6,0,2,0,4,5,10,12,8,3] [] [] t160226 = true := by
  decide +kernel
def t160225 : CertTree := (.dual 21 [(1,p 0xb96940b49c5a4c3c618828c2),(1,p 0xb96940a49c4a4c2c418820c2)] [])
theorem t160225_ok : checkTreeNode 12 85 13 [1,6,0,2,12,4,5,10,0,8,3] [] [] t160225 = true := by
  decide +kernel
def t160224 : CertTree := (.conflictDup 0 3 5 8)
theorem t160224_ok : checkTreeNode 12 85 13 [1,6,12,2,0,4,5,10,0,8,3] [] [] t160224 = true := by
  decide +kernel
def t160223 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t160223_ok : checkTreeNode 12 85 13 [1,6,0,2,0,4,5,10,0,8,3] [12] [] t160223 = true := by
  decide +kernel
def t160222 : CertTree := (.conflictDup 3 6 8 11)
theorem t160222_ok : checkTreeNode 12 85 13 [1,5,0,2,12,4,9,11,8,7,3] [] [] t160222 = true := by
  decide +kernel
def t160221 : CertTree := (.conflictDup 0 3 8 11)
theorem t160221_ok : checkTreeNode 12 85 13 [1,5,12,2,0,4,9,11,8,7,3] [] [] t160221 = true := by
  decide +kernel
def t160220 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160220_ok : checkTreeNode 12 85 13 [1,5,0,2,0,4,9,11,8,7,3] [12] [] t160220 = true := by
  decide +kernel
def t160219 : CertTree := (.advance 3 5 t187659)
theorem t160219_ok : checkTreeNode 12 85 13 [1,5,0,2,11,4,8,0,9,7,3] [] [] t160219 = true := by
  dsimp only [t160219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187659_ok]
  decide +kernel
def t121781 : CertTree := (.branch false t160227 [(2,t160228),(4,t160229),(7,t160230)])
theorem t121781_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,5,0,10,8,3] [] [] t121781 = true := by
  dsimp only [t121781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160227_ok,t160228_ok,t160229_ok,t160230_ok]
  decide +kernel
def t121780 : CertTree := (.branch false t160223 [(2,t160224),(4,t160225),(8,t160226)])
theorem t121780_ok : checkTreeNode 12 85 12 [1,6,0,2,0,4,5,10,0,8,3] [] [] t121780 = true := by
  dsimp only [t121780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160223_ok,t160224_ok,t160225_ok,t160226_ok]
  decide +kernel
def t121779 : CertTree := (.conflictDup 5 7 8 10)
theorem t121779_ok : checkTreeNode 12 85 12 [1,5,0,2,0,4,11,9,8,7,3] [] [] t121779 = true := by
  decide +kernel
def t121778 : CertTree := (.conflictDup 4 6 8 10)
theorem t121778_ok : checkTreeNode 12 85 12 [1,5,0,2,11,4,0,9,8,7,3] [] [] t121778 = true := by
  decide +kernel
def t121777 : CertTree := (.conflictDup 1 4 8 11)
theorem t121777_ok : checkTreeNode 12 85 12 [1,5,11,2,0,4,0,9,8,7,3] [] [] t121777 = true := by
  decide +kernel
def t121776 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121776_ok : checkTreeNode 12 85 12 [1,5,0,2,0,4,0,9,8,7,3] [11] [] t121776 = true := by
  decide +kernel
def t121775 : CertTree := (.branch false t160220 [(2,t160221),(4,t160222)])
theorem t121775_ok : checkTreeNode 12 85 12 [1,5,0,2,0,4,9,11,8,7,3] [] [] t121775 = true := by
  dsimp only [t121775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160220_ok,t160221_ok,t160222_ok]
  decide +kernel
def t121774 : CertTree := (.conflictDup 4 6 8 10)
theorem t121774_ok : checkTreeNode 12 85 12 [1,5,0,2,11,4,9,0,8,7,3] [] [] t121774 = true := by
  decide +kernel
def t121773 : CertTree := (.conflictDup 1 4 8 11)
theorem t121773_ok : checkTreeNode 12 85 12 [1,5,11,2,0,4,9,0,8,7,3] [] [] t121773 = true := by
  decide +kernel
def t121772 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121772_ok : checkTreeNode 12 85 12 [1,5,0,2,0,4,9,0,8,7,3] [11] [] t121772 = true := by
  decide +kernel
def t121771 : CertTree := (.conflictDup 6 8 8 11)
theorem t121771_ok : checkTreeNode 12 85 12 [1,5,0,2,0,4,11,8,9,7,3] [] [] t121771 = true := by
  decide +kernel
def t121770 : CertTree := (.conflictDup 3 6 7 9)
theorem t121770_ok : checkTreeNode 12 85 12 [1,5,0,2,11,4,0,8,9,7,3] [] [] t121770 = true := by
  decide +kernel
def t121769 : CertTree := (.conflictDup 0 4 8 11)
theorem t121769_ok : checkTreeNode 12 85 12 [1,5,11,2,0,4,0,8,9,7,3] [] [] t121769 = true := by
  decide +kernel
def t121768 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121768_ok : checkTreeNode 12 85 12 [1,5,0,2,0,4,0,8,9,7,3] [11] [] t121768 = true := by
  decide +kernel
def t121767 : CertTree := (.conflictDup 5 8 8 11)
theorem t121767_ok : checkTreeNode 12 85 12 [1,5,0,2,0,4,9,8,11,7,3] [] [] t121767 = true := by
  decide +kernel
def t121766 : CertTree := (.conflictDup 3 6 6 8)
theorem t121766_ok : checkTreeNode 12 85 12 [1,5,0,2,11,4,9,8,0,7,3] [] [] t121766 = true := by
  decide +kernel
def t121765 : CertTree := (.conflictDup 0 3 6 8)
theorem t121765_ok : checkTreeNode 12 85 12 [1,5,11,2,0,4,9,8,0,7,3] [] [] t121765 = true := by
  decide +kernel
def t121764 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121764_ok : checkTreeNode 12 85 12 [1,5,0,2,0,4,9,8,0,7,3] [11] [] t121764 = true := by
  decide +kernel
def t121763 : CertTree := (.conflictDup 6 8 8 11)
theorem t121763_ok : checkTreeNode 12 85 12 [1,5,0,2,0,4,8,11,9,7,3] [] [] t121763 = true := by
  decide +kernel
def t121762 : CertTree := (.advance 5 7 t160219)
theorem t121762_ok : checkTreeNode 12 85 12 [1,5,0,2,11,4,8,0,9,7,3] [] [] t121762 = true := by
  dsimp only [t121762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160219_ok]
  decide +kernel
def t121761 : CertTree := (.conflictDup 0 4 8 11)
theorem t121761_ok : checkTreeNode 12 85 12 [1,5,11,2,0,4,8,0,9,7,3] [] [] t121761 = true := by
  decide +kernel
def t121760 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121760_ok : checkTreeNode 12 85 12 [1,5,0,2,0,4,8,0,9,7,3] [11] [] t121760 = true := by
  decide +kernel
def t121759 : CertTree := (.conflictDup 5 8 8 11)
theorem t121759_ok : checkTreeNode 12 85 12 [1,5,0,2,0,4,8,9,11,7,3] [] [] t121759 = true := by
  decide +kernel
def t121758 : CertTree := (.conflictDup 3 6 6 8)
theorem t121758_ok : checkTreeNode 12 85 12 [1,5,0,2,11,4,8,9,0,7,3] [] [] t121758 = true := by
  decide +kernel
def t121757 : CertTree := (.conflictDup 0 3 6 8)
theorem t121757_ok : checkTreeNode 12 85 12 [1,5,11,2,0,4,8,9,0,7,3] [] [] t121757 = true := by
  decide +kernel
def t121756 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121756_ok : checkTreeNode 12 85 12 [1,5,0,2,0,4,8,9,0,7,3] [11] [] t121756 = true := by
  decide +kernel
def t84798 : CertTree := (.advance 9 11 t121781)
theorem t84798_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,5,0,10,8,3] [] [] t84798 = true := by
  dsimp only [t84798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121781_ok]
  decide +kernel
def t84797 : CertTree := (.advance 9 11 t121780)
theorem t84797_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,5,10,0,8,3] [] [] t84797 = true := by
  dsimp only [t84797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121780_ok]
  decide +kernel
def t84796 : CertTree := (.dual 9998 [(769,p 0x5d72d0714830841442083c618830c2),(1539,p 0x4a52)] [])
theorem t84796_ok : checkTreeNode 12 85 11 [1,6,0,2,10,4,5,0,0,8,3] [] [] t84796 = true := by
  decide +kernel
def t84795 : CertTree := (.dual 4 [(1,p 0xba2420e21061a3148),(1,p 0x264210)] [])
theorem t84795_ok : checkTreeNode 12 85 11 [1,6,10,2,0,4,5,0,0,8,3] [] [] t84795 = true := by
  decide +kernel
def t84794 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84794_ok : checkTreeNode 12 85 11 [1,6,0,2,0,4,5,0,0,8,3] [10] [] t84794 = true := by
  decide +kernel
def t84793 : CertTree := (.branch false t121776 [(2,t121777),(4,t121778),(6,t121779)])
theorem t84793_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,0,9,8,7,3] [] [] t84793 = true := by
  dsimp only [t84793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121776_ok,t121777_ok,t121778_ok,t121779_ok]
  decide +kernel
def t84792 : CertTree := (.branch false t121772 [(2,t121773),(4,t121774),(7,t121775)])
theorem t84792_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,9,0,8,7,3] [] [] t84792 = true := by
  dsimp only [t84792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121772_ok,t121773_ok,t121774_ok,t121775_ok]
  decide +kernel
def t84791 : CertTree := (.branch false t121768 [(2,t121769),(4,t121770),(6,t121771)])
theorem t84791_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,0,8,9,7,3] [] [] t84791 = true := by
  dsimp only [t84791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121768_ok,t121769_ok,t121770_ok,t121771_ok]
  decide +kernel
def t84790 : CertTree := (.branch false t121764 [(2,t121765),(4,t121766),(8,t121767)])
theorem t84790_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,9,8,0,7,3] [] [] t84790 = true := by
  dsimp only [t84790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121764_ok,t121765_ok,t121766_ok,t121767_ok]
  decide +kernel
def t84789 : CertTree := (.branch false t121760 [(2,t121761),(4,t121762),(7,t121763)])
theorem t84789_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,8,0,9,7,3] [] [] t84789 = true := by
  dsimp only [t84789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121760_ok,t121761_ok,t121762_ok,t121763_ok]
  decide +kernel
def t84788 : CertTree := (.branch false t121756 [(2,t121757),(4,t121758),(8,t121759)])
theorem t84788_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,8,9,0,7,3] [] [] t84788 = true := by
  dsimp only [t84788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121756_ok,t121757_ok,t121758_ok,t121759_ok]
  decide +kernel
def t84787 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84787_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,10,9,7,8,3] [] [] t84787 = true := by
  decide +kernel
def t84786 : CertTree := (.conflictDup 3 6 7 9)
theorem t84786_ok : checkTreeNode 12 85 11 [1,5,0,2,10,4,0,9,7,8,3] [] [] t84786 = true := by
  decide +kernel
def t84785 : CertTree := (.conflictDup 0 4 8 11)
theorem t84785_ok : checkTreeNode 12 85 11 [1,5,10,2,0,4,0,9,7,8,3] [] [] t84785 = true := by
  decide +kernel
def t84784 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84784_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,0,9,7,8,3] [10] [] t84784 = true := by
  decide +kernel
def t84783 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84783_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,9,10,7,8,3] [] [] t84783 = true := by
  decide +kernel
def t84782 : CertTree := (.dual 2 [(1,p 0x842020c6),(1,p 0x4210)] [])
theorem t84782_ok : checkTreeNode 12 85 11 [1,5,0,2,10,4,9,0,7,8,3] [] [] t84782 = true := by
  decide +kernel
def t84781 : CertTree := (.conflictDup 0 4 8 11)
theorem t84781_ok : checkTreeNode 12 85 11 [1,5,10,2,0,4,9,0,7,8,3] [] [] t84781 = true := by
  decide +kernel
def t84780 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84780_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,9,0,7,8,3] [10] [] t84780 = true := by
  decide +kernel
def t84779 : CertTree := (.dual 10002 [(417,p 0x22414834618830c2),(416,p 0x1e394824418820c2),(417,p 0x1a314824418820c2)] [])
theorem t84779_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,10,8,7,9,3] [] [] t84779 = true := by
  decide +kernel
def t84778 : CertTree := (.conflictDup 3 5 9 11)
theorem t84778_ok : checkTreeNode 12 85 11 [1,5,0,2,10,4,0,8,7,9,3] [] [] t84778 = true := by
  decide +kernel
def t84777 : CertTree := (.conflictDup 2 4 9 11)
theorem t84777_ok : checkTreeNode 12 85 11 [1,5,10,2,0,4,0,8,7,9,3] [] [] t84777 = true := by
  decide +kernel
def t84776 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84776_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,0,8,7,9,3] [10] [] t84776 = true := by
  decide +kernel
def t84775 : CertTree := (.conflictDup 6 8 8 10)
theorem t84775_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,10,7,9,8,3] [] [] t84775 = true := by
  decide +kernel
def t84774 : CertTree := (.conflictDup 3 6 7 9)
theorem t84774_ok : checkTreeNode 12 85 11 [1,5,0,2,10,4,0,7,9,8,3] [] [] t84774 = true := by
  decide +kernel
def t84773 : CertTree := (.conflictDup 1 4 8 10)
theorem t84773_ok : checkTreeNode 12 85 11 [1,5,10,2,0,4,0,7,9,8,3] [] [] t84773 = true := by
  decide +kernel
def t84772 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84772_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,0,7,9,8,3] [10] [] t84772 = true := by
  decide +kernel
def t84771 : CertTree := (.dual 10002 [(233,p 0x2241483c618830c2),(697,p 0x1e394824418820c2),(465,p 0x1e314824418820c2)] [])
theorem t84771_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,9,7,10,8,3] [] [] t84771 = true := by
  decide +kernel
def t84770 : CertTree := (.conflictDup 3 6 6 8)
theorem t84770_ok : checkTreeNode 12 85 11 [1,5,0,2,10,4,9,7,0,8,3] [] [] t84770 = true := by
  decide +kernel
def t84769 : CertTree := (.conflictDup 0 3 6 8)
theorem t84769_ok : checkTreeNode 12 85 11 [1,5,10,2,0,4,9,7,0,8,3] [] [] t84769 = true := by
  decide +kernel
def t84768 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84768_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,9,7,0,8,3] [10] [] t84768 = true := by
  decide +kernel
def t84767 : CertTree := (.conflictDup 6 8 8 10)
theorem t84767_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,10,7,8,9,3] [] [] t84767 = true := by
  decide +kernel
def t84766 : CertTree := (.conflictDup 3 5 9 11)
theorem t84766_ok : checkTreeNode 12 85 11 [1,5,0,2,10,4,0,7,8,9,3] [] [] t84766 = true := by
  decide +kernel
def t84765 : CertTree := (.conflictDup 2 4 9 11)
theorem t84765_ok : checkTreeNode 12 85 11 [1,5,10,2,0,4,0,7,8,9,3] [] [] t84765 = true := by
  decide +kernel
def t84764 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84764_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,0,7,8,9,3] [10] [] t84764 = true := by
  decide +kernel
def t84763 : CertTree := (.conflictDup 6 8 8 10)
theorem t84763_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,7,10,8,9,3] [] [] t84763 = true := by
  decide +kernel
def t84762 : CertTree := (.conflictDup 3 5 9 11)
theorem t84762_ok : checkTreeNode 12 85 11 [1,5,0,2,10,4,7,0,8,9,3] [] [] t84762 = true := by
  decide +kernel
def t84761 : CertTree := (.conflictDup 2 4 9 11)
theorem t84761_ok : checkTreeNode 12 85 11 [1,5,10,2,0,4,7,0,8,9,3] [] [] t84761 = true := by
  decide +kernel
def t84760 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84760_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,7,0,8,9,3] [10] [] t84760 = true := by
  decide +kernel
def t84759 : CertTree := (.conflictDup 5 8 8 10)
theorem t84759_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,7,8,10,9,3] [] [] t84759 = true := by
  decide +kernel
def t84758 : CertTree := (.conflictDup 3 5 9 11)
theorem t84758_ok : checkTreeNode 12 85 11 [1,5,0,2,10,4,7,8,0,9,3] [] [] t84758 = true := by
  decide +kernel
def t84757 : CertTree := (.conflictDup 2 4 9 11)
theorem t84757_ok : checkTreeNode 12 85 11 [1,5,10,2,0,4,7,8,0,9,3] [] [] t84757 = true := by
  decide +kernel
def t84756 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84756_ok : checkTreeNode 12 85 11 [1,5,0,2,0,4,7,8,0,9,3] [10] [] t84756 = true := by
  decide +kernel
def t48792 : CertTree := (.branch false t84794 [(2,t84795),(4,t84796),(7,t84797),(8,t84798)])
theorem t48792_ok : checkTreeNode 12 85 10 [1,6,0,2,0,4,5,0,0,8,3] [] [] t48792 = true := by
  dsimp only [t48792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84794_ok,t84795_ok,t84796_ok,t84797_ok,t84798_ok]
  decide +kernel
def t48791 : CertTree := (.advance 9 11 t84793)
theorem t48791_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,0,9,8,7,3] [] [] t48791 = true := by
  dsimp only [t48791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84793_ok]
  decide +kernel
def t48790 : CertTree := (.advance 9 11 t84792)
theorem t48790_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,9,0,8,7,3] [] [] t48790 = true := by
  dsimp only [t48790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84792_ok]
  decide +kernel
def t48789 : CertTree := (.conflictDup 3 6 8 10)
theorem t48789_ok : checkTreeNode 12 85 10 [1,5,0,2,9,4,0,0,8,7,3] [] [] t48789 = true := by
  decide +kernel
def t48788 : CertTree := (.conflictDup 0 3 8 10)
theorem t48788_ok : checkTreeNode 12 85 10 [1,5,9,2,0,4,0,0,8,7,3] [] [] t48788 = true := by
  decide +kernel
def t48787 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48787_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,0,0,8,7,3] [9] [] t48787 = true := by
  decide +kernel
def t48786 : CertTree := (.advance 9 11 t84791)
theorem t48786_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,0,8,9,7,3] [] [] t48786 = true := by
  dsimp only [t48786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84791_ok]
  decide +kernel
def t48785 : CertTree := (.advance 9 11 t84790)
theorem t48785_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,9,8,0,7,3] [] [] t48785 = true := by
  dsimp only [t48785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84790_ok]
  decide +kernel
def t48784 : CertTree := (.dual 9998 [(278,p 0x5cb4a0b94730939441c834618830c2),(555,p 0x5cb4a0a92730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t48784_ok : checkTreeNode 12 85 10 [1,5,0,2,9,4,0,8,0,7,3] [] [] t48784 = true := by
  decide +kernel
def t48783 : CertTree := (.dual 8 [(1,p 0xb92941120e61a3148),(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t48783_ok : checkTreeNode 12 85 10 [1,5,9,2,0,4,0,8,0,7,3] [] [] t48783 = true := by
  decide +kernel
def t48782 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48782_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,0,8,0,7,3] [9] [] t48782 = true := by
  decide +kernel
def t48781 : CertTree := (.advance 9 11 t84789)
theorem t48781_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,8,0,9,7,3] [] [] t48781 = true := by
  dsimp only [t48781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84789_ok]
  decide +kernel
def t48780 : CertTree := (.advance 9 11 t84788)
theorem t48780_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,8,9,0,7,3] [] [] t48780 = true := by
  dsimp only [t48780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84788_ok]
  decide +kernel
def t48779 : CertTree := (.dual 9997 [(833,p 0x2eb928389418420a34618830c2),(2500,p 0x264210)] [])
theorem t48779_ok : checkTreeNode 12 85 10 [1,5,0,2,9,4,8,0,0,7,3] [] [] t48779 = true := by
  decide +kernel
def t48778 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t48778_ok : checkTreeNode 12 85 10 [1,5,9,2,0,4,8,0,0,7,3] [] [] t48778 = true := by
  decide +kernel
def t48777 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t48777_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,8,0,0,7,3] [9] [] t48777 = true := by
  decide +kernel
def t48776 : CertTree := (.branch false t84784 [(2,t84785),(4,t84786),(6,t84787)])
theorem t48776_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,0,9,7,8,3] [] [] t48776 = true := by
  dsimp only [t48776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84784_ok,t84785_ok,t84786_ok,t84787_ok]
  decide +kernel
def t48775 : CertTree := (.branch false t84780 [(2,t84781),(4,t84782),(7,t84783)])
theorem t48775_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,9,0,7,8,3] [] [] t48775 = true := by
  dsimp only [t48775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84780_ok,t84781_ok,t84782_ok,t84783_ok]
  decide +kernel
def t48774 : CertTree := (.conflictDup 3 5 9 11)
theorem t48774_ok : checkTreeNode 12 85 10 [1,5,0,2,9,4,0,0,7,8,3] [] [] t48774 = true := by
  decide +kernel
def t48773 : CertTree := (.conflictDup 2 4 9 11)
theorem t48773_ok : checkTreeNode 12 85 10 [1,5,9,2,0,4,0,0,7,8,3] [] [] t48773 = true := by
  decide +kernel
def t48772 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48772_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,0,0,7,8,3] [9] [] t48772 = true := by
  decide +kernel
def t48771 : CertTree := (.branch false t84776 [(2,t84777),(4,t84778),(6,t84779)])
theorem t48771_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,0,8,7,9,3] [] [] t48771 = true := by
  dsimp only [t48771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84776_ok,t84777_ok,t84778_ok,t84779_ok]
  decide +kernel
def t48770 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48770_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,9,8,7,0,3] [] [] t48770 = true := by
  decide +kernel
def t48769 : CertTree := (.conflictDup 3 6 7 9)
theorem t48769_ok : checkTreeNode 12 85 10 [1,5,0,2,9,4,0,8,7,0,3] [] [] t48769 = true := by
  decide +kernel
def t48768 : CertTree := (.conflictDup 0 3 7 9)
theorem t48768_ok : checkTreeNode 12 85 10 [1,5,9,2,0,4,0,8,7,0,3] [] [] t48768 = true := by
  decide +kernel
def t48767 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t48767_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,0,8,7,0,3] [9] [] t48767 = true := by
  decide +kernel
def t48766 : CertTree := (.conflictDup 5 7 9 11)
theorem t48766_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,8,0,7,9,3] [] [] t48766 = true := by
  decide +kernel
def t48765 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48765_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,8,9,7,0,3] [] [] t48765 = true := by
  decide +kernel
def t48764 : CertTree := (.dual 10005 [(667,p 0xb96a4972d071483094144a083c718838c2),(4000,p 0x5294)] [])
theorem t48764_ok : checkTreeNode 12 85 10 [1,5,0,2,9,4,8,0,7,0,3] [] [] t48764 = true := by
  decide +kernel
def t48763 : CertTree := (.dual 5000 [(111,p 0xb96a495250712830f1ca40a51852882942),(667,p 0x172d49264a0e21061e2948),(444,p 0xb96a49121071a2948)] [])
theorem t48763_ok : checkTreeNode 12 85 10 [1,5,9,2,0,4,8,0,7,0,3] [] [] t48763 = true := by
  decide +kernel
def t48762 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48762_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,8,0,7,0,3] [9] [] t48762 = true := by
  decide +kernel
def t48761 : CertTree := (.branch false t84772 [(2,t84773),(4,t84774),(6,t84775)])
theorem t48761_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,0,7,9,8,3] [] [] t48761 = true := by
  dsimp only [t48761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84772_ok,t84773_ok,t84774_ok,t84775_ok]
  decide +kernel
def t48760 : CertTree := (.branch false t84768 [(2,t84769),(4,t84770),(8,t84771)])
theorem t48760_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,9,7,0,8,3] [] [] t48760 = true := by
  dsimp only [t48760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84768_ok,t84769_ok,t84770_ok,t84771_ok]
  decide +kernel
def t48759 : CertTree := (.conflictDup 3 5 9 11)
theorem t48759_ok : checkTreeNode 12 85 10 [1,5,0,2,9,4,0,7,0,8,3] [] [] t48759 = true := by
  decide +kernel
def t48758 : CertTree := (.conflictDup 2 4 9 11)
theorem t48758_ok : checkTreeNode 12 85 10 [1,5,9,2,0,4,0,7,0,8,3] [] [] t48758 = true := by
  decide +kernel
def t48757 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48757_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,0,7,0,8,3] [9] [] t48757 = true := by
  decide +kernel
def t48756 : CertTree := (.branch false t84764 [(2,t84765),(4,t84766),(6,t84767)])
theorem t48756_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,0,7,8,9,3] [] [] t48756 = true := by
  dsimp only [t48756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84764_ok,t84765_ok,t84766_ok,t84767_ok]
  decide +kernel
def t48755 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48755_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,9,7,8,0,3] [] [] t48755 = true := by
  decide +kernel
def t48754 : CertTree := (.conflictDup 3 6 7 9)
theorem t48754_ok : checkTreeNode 12 85 10 [1,5,0,2,9,4,0,7,8,0,3] [] [] t48754 = true := by
  decide +kernel
def t48753 : CertTree := (.conflictDup 0 3 7 9)
theorem t48753_ok : checkTreeNode 12 85 10 [1,5,9,2,0,4,0,7,8,0,3] [] [] t48753 = true := by
  decide +kernel
def t48752 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t48752_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,0,7,8,0,3] [9] [] t48752 = true := by
  decide +kernel
def t48751 : CertTree := (.conflictDup 5 7 9 11)
theorem t48751_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,8,7,0,9,3] [] [] t48751 = true := by
  decide +kernel
def t48750 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48750_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,8,7,9,0,3] [] [] t48750 = true := by
  decide +kernel
def t48749 : CertTree := (.conflictDup 3 6 6 8)
theorem t48749_ok : checkTreeNode 12 85 10 [1,5,0,2,9,4,8,7,0,0,3] [] [] t48749 = true := by
  decide +kernel
def t48748 : CertTree := (.conflictDup 0 3 6 8)
theorem t48748_ok : checkTreeNode 12 85 10 [1,5,9,2,0,4,8,7,0,0,3] [] [] t48748 = true := by
  decide +kernel
def t48747 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t48747_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,8,7,0,0,3] [9] [] t48747 = true := by
  decide +kernel
def t48746 : CertTree := (.branch false t84760 [(2,t84761),(4,t84762),(7,t84763)])
theorem t48746_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,7,0,8,9,3] [] [] t48746 = true := by
  dsimp only [t48746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84760_ok,t84761_ok,t84762_ok,t84763_ok]
  decide +kernel
def t48745 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48745_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,7,9,8,0,3] [] [] t48745 = true := by
  decide +kernel
def t48744 : CertTree := (.conflictDup 3 5 5 7)
theorem t48744_ok : checkTreeNode 12 85 10 [1,5,0,2,9,4,7,0,8,0,3] [] [] t48744 = true := by
  decide +kernel
def t48743 : CertTree := (.conflictDup 2 4 5 7)
theorem t48743_ok : checkTreeNode 12 85 10 [1,5,9,2,0,4,7,0,8,0,3] [] [] t48743 = true := by
  decide +kernel
def t48742 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48742_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,7,0,8,0,3] [9] [] t48742 = true := by
  decide +kernel
def t48741 : CertTree := (.branch false t84756 [(2,t84757),(4,t84758),(8,t84759)])
theorem t48741_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,7,8,0,9,3] [] [] t48741 = true := by
  dsimp only [t48741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84756_ok,t84757_ok,t84758_ok,t84759_ok]
  decide +kernel
def t48740 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48740_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,7,8,9,0,3] [] [] t48740 = true := by
  decide +kernel
def t48739 : CertTree := (.conflictDup 3 6 6 8)
theorem t48739_ok : checkTreeNode 12 85 10 [1,5,0,2,9,4,7,8,0,0,3] [] [] t48739 = true := by
  decide +kernel
def t48738 : CertTree := (.conflictDup 0 3 6 8)
theorem t48738_ok : checkTreeNode 12 85 10 [1,5,9,2,0,4,7,8,0,0,3] [] [] t48738 = true := by
  decide +kernel
def t48737 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t48737_ok : checkTreeNode 12 85 10 [1,5,0,2,0,4,7,8,0,0,3] [9] [] t48737 = true := by
  decide +kernel
def t25078 : CertTree := (.conflictDup 6 8 8 10)
theorem t25078_ok : checkTreeNode 12 85 9 [1,0,0,2,0,4,5,8,6,7,3] [] [] t25078 = true := by
  decide +kernel
def t25077 : CertTree := (.conflictDup 3 5 9 11)
theorem t25077_ok : checkTreeNode 12 85 9 [1,0,0,2,8,4,5,0,6,7,3] [] [] t25077 = true := by
  decide +kernel
def t25076 : CertTree := (.conflictDup 2 4 9 11)
theorem t25076_ok : checkTreeNode 12 85 9 [1,0,8,2,0,4,5,0,6,7,3] [] [] t25076 = true := by
  decide +kernel
def t25075 : CertTree := (.conflictDup 0 2 5 7)
theorem t25075_ok : checkTreeNode 12 85 9 [1,8,0,2,0,4,5,0,6,7,3] [] [] t25075 = true := by
  decide +kernel
def t25074 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t25074_ok : checkTreeNode 12 85 9 [1,0,0,2,0,4,5,0,6,7,3] [8] [] t25074 = true := by
  decide +kernel
def t25073 : CertTree := (.advance 5 7 t48792)
theorem t25073_ok : checkTreeNode 12 85 9 [1,6,0,2,0,4,5,0,0,8,3] [] [] t25073 = true := by
  dsimp only [t25073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48792_ok]
  decide +kernel
def t25072 : CertTree := (.dual 20 [(1,p 0x172d492e4a0e25061e39482c418820c2),(1,p 0x172d492a4a0e21061e39482c418820c2),(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t25072_ok : checkTreeNode 12 85 9 [1,6,0,2,0,4,5,0,8,0,3] [] [] t25072 = true := by
  decide +kernel
def t25071 : CertTree := (.dual 9997 [(270,p 0x175cb4a05a4e2d262241483c618830c2),(811,p 0x175ca4a04a4e25261e394824418820c2),(270,p 0x5d725281a314824418820c2)] [])
theorem t25071_ok : checkTreeNode 12 85 9 [1,6,0,2,0,4,5,8,0,0,3] [] [] t25071 = true := by
  decide +kernel
def t25070 : CertTree := (.dual 10005 [(222,p 0x175d72d0716830a4144a083c718838c2),(445,p 0x175d72d0714830941442083c718838c2),(1333,p 0x2a4a52)] [])
theorem t25070_ok : checkTreeNode 12 85 9 [1,6,0,2,8,4,5,0,0,0,3] [] [] t25070 = true := by
  decide +kernel
def t25069 : CertTree := (.dual 4998 [(144,p 0x175d72d0716831120a41051872883942),(529,p 0x2eba2420e21061a2948),(96,p 0x175d121071a2948),(529,p 0x5d344841c294a)] [])
theorem t25069_ok : checkTreeNode 12 85 9 [1,6,8,2,0,4,5,0,0,0,3] [] [] t25069 = true := by
  decide +kernel
def t25068 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t25068_ok : checkTreeNode 12 85 9 [1,6,0,2,0,4,5,0,0,0,3] [8] [] t25068 = true := by
  decide +kernel
def t25067 : CertTree := (.branch false t48787 [(2,t48788),(4,t48789),(6,t48790),(7,t48791)])
theorem t25067_ok : checkTreeNode 12 85 9 [1,5,0,2,0,4,0,0,8,7,3] [] [] t25067 = true := by
  dsimp only [t25067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48787_ok,t48788_ok,t48789_ok,t48790_ok,t48791_ok]
  decide +kernel
def t25066 : CertTree := (.branch false t48782 [(2,t48783),(4,t48784),(6,t48785),(8,t48786)])
theorem t25066_ok : checkTreeNode 12 85 9 [1,5,0,2,0,4,0,8,0,7,3] [] [] t25066 = true := by
  dsimp only [t25066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48782_ok,t48783_ok,t48784_ok,t48785_ok,t48786_ok]
  decide +kernel
def t25065 : CertTree := (.branch false t48777 [(2,t48778),(4,t48779),(7,t48780),(8,t48781)])
theorem t25065_ok : checkTreeNode 12 85 9 [1,5,0,2,0,4,8,0,0,7,3] [] [] t25065 = true := by
  dsimp only [t25065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48777_ok,t48778_ok,t48779_ok,t48780_ok,t48781_ok]
  decide +kernel
def t25064 : CertTree := (.conflictDup 3 5 9 11)
theorem t25064_ok : checkTreeNode 12 85 9 [1,5,0,2,8,4,0,0,0,7,3] [] [] t25064 = true := by
  decide +kernel
def t25063 : CertTree := (.conflictDup 2 4 9 11)
theorem t25063_ok : checkTreeNode 12 85 9 [1,5,8,2,0,4,0,0,0,7,3] [] [] t25063 = true := by
  decide +kernel
def t25062 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t25062_ok : checkTreeNode 12 85 9 [1,5,0,2,0,4,0,0,0,7,3] [8] [] t25062 = true := by
  decide +kernel
def t25061 : CertTree := (.branch false t48772 [(2,t48773),(4,t48774),(6,t48775),(7,t48776)])
theorem t25061_ok : checkTreeNode 12 85 9 [1,5,0,2,0,4,0,0,7,8,3] [] [] t25061 = true := by
  dsimp only [t25061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48772_ok,t48773_ok,t48774_ok,t48775_ok,t48776_ok]
  decide +kernel
def t25060 : CertTree := (.branch false t48767 [(2,t48768),(4,t48769),(6,t48770),(9,t48771)])
theorem t25060_ok : checkTreeNode 12 85 9 [1,5,0,2,0,4,0,8,7,0,3] [] [] t25060 = true := by
  dsimp only [t25060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48767_ok,t48768_ok,t48769_ok,t48770_ok,t48771_ok]
  decide +kernel
def t25059 : CertTree := (.branch false t48762 [(2,t48763),(4,t48764),(7,t48765),(9,t48766)])
theorem t25059_ok : checkTreeNode 12 85 9 [1,5,0,2,0,4,8,0,7,0,3] [] [] t25059 = true := by
  dsimp only [t25059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48762_ok,t48763_ok,t48764_ok,t48765_ok,t48766_ok]
  decide +kernel
def t25058 : CertTree := (.dual 9998 [(833,p 0x172d492e992730839439c834618830c2),(2500,p 0x2d4a2239ce)] [])
theorem t25058_ok : checkTreeNode 12 85 9 [1,5,0,2,8,4,0,0,7,0,3] [] [] t25058 = true := by
  decide +kernel
def t25057 : CertTree := (.dual 10001 [(263,p 0x172d492eb9273111ca40c51852882942),(790,p 0x5cb524ba641cc3c62902946),(789,p 0x2e5a924511ce61a2948)] [])
theorem t25057_ok : checkTreeNode 12 85 9 [1,5,8,2,0,4,0,0,7,0,3] [] [] t25057 = true := by
  decide +kernel
def t25056 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t25056_ok : checkTreeNode 12 85 9 [1,5,0,2,0,4,0,0,7,0,3] [8] [] t25056 = true := by
  decide +kernel
def t25055 : CertTree := (.branch false t48757 [(2,t48758),(4,t48759),(6,t48760),(8,t48761)])
theorem t25055_ok : checkTreeNode 12 85 9 [1,5,0,2,0,4,0,7,0,8,3] [] [] t25055 = true := by
  dsimp only [t25055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48757_ok,t48758_ok,t48759_ok,t48760_ok,t48761_ok]
  decide +kernel
def t25054 : CertTree := (.branch false t48752 [(2,t48753),(4,t48754),(6,t48755),(9,t48756)])
theorem t25054_ok : checkTreeNode 12 85 9 [1,5,0,2,0,4,0,7,8,0,3] [] [] t25054 = true := by
  dsimp only [t25054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48752_ok,t48753_ok,t48754_ok,t48755_ok,t48756_ok]
  decide +kernel
def t25053 : CertTree := (.branch false t48747 [(2,t48748),(4,t48749),(8,t48750),(9,t48751)])
theorem t25053_ok : checkTreeNode 12 85 9 [1,5,0,2,0,4,8,7,0,0,3] [] [] t25053 = true := by
  dsimp only [t25053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48747_ok,t48748_ok,t48749_ok,t48750_ok,t48751_ok]
  decide +kernel
def t25052 : CertTree := (.dual 9998 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t25052_ok : checkTreeNode 12 85 9 [1,5,0,2,8,4,0,7,0,0,3] [] [] t25052 = true := by
  decide +kernel
def t25051 : CertTree := (.dual 16 [(2,p 0x5d72d282641cc3c62902946),(1,p 0x2e992941120e61a2948),(1,p 0xa528294a)] [])
theorem t25051_ok : checkTreeNode 12 85 9 [1,5,8,2,0,4,0,7,0,0,3] [] [] t25051 = true := by
  decide +kernel
def t25050 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t25050_ok : checkTreeNode 12 85 9 [1,5,0,2,0,4,0,7,0,0,3] [8] [] t25050 = true := by
  decide +kernel
def t25049 : CertTree := (.conflictDup 5 7 9 11)
theorem t25049_ok : checkTreeNode 12 85 9 [1,5,0,2,0,4,7,0,0,8,3] [] [] t25049 = true := by
  decide +kernel
def t25048 : CertTree := (.branch false t48742 [(2,t48743),(4,t48744),(7,t48745),(9,t48746)])
theorem t25048_ok : checkTreeNode 12 85 9 [1,5,0,2,0,4,7,0,8,0,3] [] [] t25048 = true := by
  dsimp only [t25048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48742_ok,t48743_ok,t48744_ok,t48745_ok,t48746_ok]
  decide +kernel
def t25047 : CertTree := (.branch false t48737 [(2,t48738),(4,t48739),(8,t48740),(9,t48741)])
theorem t25047_ok : checkTreeNode 12 85 9 [1,5,0,2,0,4,7,8,0,0,3] [] [] t25047 = true := by
  dsimp only [t25047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48737_ok,t48738_ok,t48739_ok,t48740_ok,t48741_ok]
  decide +kernel
def t25046 : CertTree := (.dual 10005 [(222,p 0x175d72d0716830a4144a083c718838c2),(445,p 0x175d72d0714830941442083c718838c2),(1333,p 0x2a4a52)] [])
theorem t25046_ok : checkTreeNode 12 85 9 [1,5,0,2,8,4,7,0,0,0,3] [] [] t25046 = true := by
  decide +kernel
def t25045 : CertTree := (.dual 10000 [(64,p 0x175d7250710830f18a40c51852882942),(1019,p 0x5d75c941c420c3c62902946),(63,p 0x5d74c941c420c3c62902946),(128,p 0x2eba6420e21061e2948),(382,p 0x175d121071a2948),(382,p 0x174c8420314a),(64,p 0x154c8420314a),(382,p 0x14a508420294a)] [])
theorem t25045_ok : checkTreeNode 12 85 9 [1,5,8,2,0,4,7,0,0,0,3] [] [] t25045 = true := by
  decide +kernel
def t25044 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t25044_ok : checkTreeNode 12 85 9 [1,5,0,2,0,4,7,0,0,0,3] [8] [] t25044 = true := by
  decide +kernel
def t12174 : CertTree := (.branch false t25074 [(1,t25075),(2,t25076),(4,t25077),(7,t25078)])
theorem t12174_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,5,0,6,7,3] [] [] t12174 = true := by
  dsimp only [t12174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25074_ok,t25075_ok,t25076_ok,t25077_ok,t25078_ok]
  decide +kernel
def t12173 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t12173_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,5,7,6,0,3] [] [] t12173 = true := by
  decide +kernel
def t12172 : CertTree := (.conflictDup 3 5 5 7)
theorem t12172_ok : checkTreeNode 12 85 8 [1,0,0,2,7,4,5,0,6,0,3] [] [] t12172 = true := by
  decide +kernel
def t12171 : CertTree := (.conflictDup 2 4 5 7)
theorem t12171_ok : checkTreeNode 12 85 8 [1,0,7,2,0,4,5,0,6,0,3] [] [] t12171 = true := by
  decide +kernel
def t12170 : CertTree := (.dual 10003 [(1429,p 0x172d492a4a0e25061e39482c418820c2),(2857,p 0x5294)] [])
theorem t12170_ok : checkTreeNode 12 85 8 [1,7,0,2,0,4,5,0,6,0,3] [] [] t12170 = true := by
  decide +kernel
def t12169 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t12169_ok : checkTreeNode 12 85 8 [1,0,0,2,0,4,5,0,6,0,3] [7] [] t12169 = true := by
  decide +kernel
def t12168 : CertTree := (.branch false t25068 [(2,t25069),(4,t25070),(7,t25071),(8,t25072),(9,t25073)])
theorem t12168_ok : checkTreeNode 12 85 8 [1,6,0,2,0,4,5,0,0,0,3] [] [] t12168 = true := by
  dsimp only [t12168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25068_ok,t25069_ok,t25070_ok,t25071_ok,t25072_ok,t25073_ok]
  decide +kernel
def t12167 : CertTree := (.branch false t25062 [(2,t25063),(4,t25064),(6,t25065),(7,t25066),(8,t25067)])
theorem t12167_ok : checkTreeNode 12 85 8 [1,5,0,2,0,4,0,0,0,7,3] [] [] t12167 = true := by
  dsimp only [t12167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25062_ok,t25063_ok,t25064_ok,t25065_ok,t25066_ok,t25067_ok]
  decide +kernel
def t12166 : CertTree := (.branch false t25056 [(2,t25057),(4,t25058),(6,t25059),(7,t25060),(9,t25061)])
theorem t12166_ok : checkTreeNode 12 85 8 [1,5,0,2,0,4,0,0,7,0,3] [] [] t12166 = true := by
  dsimp only [t12166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25056_ok,t25057_ok,t25058_ok,t25059_ok,t25060_ok,t25061_ok]
  decide +kernel
def t12165 : CertTree := (.branch false t25050 [(2,t25051),(4,t25052),(6,t25053),(8,t25054),(9,t25055)])
theorem t12165_ok : checkTreeNode 12 85 8 [1,5,0,2,0,4,0,7,0,0,3] [] [] t12165 = true := by
  dsimp only [t12165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25050_ok,t25051_ok,t25052_ok,t25053_ok,t25054_ok,t25055_ok]
  decide +kernel
def t12164 : CertTree := (.branch false t25044 [(2,t25045),(4,t25046),(7,t25047),(8,t25048),(9,t25049)])
theorem t12164_ok : checkTreeNode 12 85 8 [1,5,0,2,0,4,7,0,0,0,3] [] [] t12164 = true := by
  dsimp only [t12164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25044_ok,t25045_ok,t25046_ok,t25047_ok,t25048_ok,t25049_ok]
  decide +kernel
def t12163 : CertTree := (.dual 10001 [(455,p 0x2ebaea92730839441c834618830c2),(454,p 0x2ebae990730839439c834518828c2),(1364,p 0x2e9a239ce),(1363,p 0x2a4a52)] [])
theorem t12163_ok : checkTreeNode 12 85 8 [1,5,0,2,7,4,0,0,0,0,3] [] [] t12163 = true := by
  decide +kernel
def t12162 : CertTree := (.dual 10000 [(64,p 0x2ebae990730f18a40c51852882942),(1019,p 0xbaeba641cc3c62902946),(63,p 0xbae9a641cc3c62902946),(128,p 0x5d74d120e61e2948),(382,p 0x5d74511ce61a2948),(382,p 0x5d344739c314a),(64,p 0x55344739c314a),(382,p 0x529444739c294a)] [])
theorem t12162_ok : checkTreeNode 12 85 8 [1,5,7,2,0,4,0,0,0,0,3] [] [] t12162 = true := by
  decide +kernel
def t12161 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t12161_ok : checkTreeNode 12 85 8 [1,5,0,2,0,4,0,0,0,0,3] [7] [] t12161 = true := by
  decide +kernel
def t5116 : CertTree := (.conflictDup 5 7 9 11)
theorem t5116_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,5,0,0,6,3] [] [] t5116 = true := by
  decide +kernel
def t5115 : CertTree := (.branch false t12169 [(1,t12170),(2,t12171),(4,t12172),(7,t12173),(9,t12174)])
theorem t5115_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,5,0,6,0,3] [] [] t5115 = true := by
  dsimp only [t5115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12169_ok,t12170_ok,t12171_ok,t12172_ok,t12173_ok,t12174_ok]
  decide +kernel
def t5114 : CertTree := (.dual 13 [(1,p 0x2eb96940b49c5a4c4482907962882),(1,p 0x5c94a448a1082)] [])
theorem t5114_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,5,6,0,0,3] [] [] t5114 = true := by
  decide +kernel
def t5113 : CertTree := (.dual 48 [(2,p 0x175d72d071283084146962882),(1,p 0xbaeb9283884185922082),(2,p 0xbaeb9083884184922082),(3,p 0x5d744841c38e1882),(1,p 0x5a9421080a1082)] [])
theorem t5113_ok : checkTreeNode 12 85 7 [1,0,0,2,6,4,5,0,0,0,3] [] [] t5113 = true := by
  decide +kernel
def t5112 : CertTree := (.dual 10003 [(417,p 0x2ebae520e25061e39481ca3122082),(625,p 0x2ebaa4a0e21061e314818a3122082),(625,p 0x175d3210710830d14a4122082)] [])
theorem t5112_ok : checkTreeNode 12 85 7 [1,0,6,2,0,4,5,0,0,0,3] [] [] t5112 = true := by
  decide +kernel
def t5111 : CertTree := (.advance 0 2 t12168)
theorem t5111_ok : checkTreeNode 12 85 7 [1,6,0,2,0,4,5,0,0,0,3] [] [] t5111 = true := by
  dsimp only [t5111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12168_ok]
  decide +kernel
def t5110 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c4472906962882),(1,p 0x5d75c941c420c3c62905922082),(2,p 0x5d75c841c420c3c62904922082),(3,p 0x2eba2420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t5110_ok : checkTreeNode 12 85 7 [1,0,0,2,0,4,5,0,0,0,3] [6] [] t5110 = true := by
  decide +kernel
def t5109 : CertTree := (.branch false t12161 [(2,t12162),(4,t12163),(6,t12164),(7,t12165),(8,t12166),(9,t12167)])
theorem t5109_ok : checkTreeNode 12 85 7 [1,5,0,2,0,4,0,0,0,0,3] [] [] t5109 = true := by
  dsimp only [t5109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12161_ok,t12162_ok,t12163_ok,t12164_ok,t12165_ok,t12166_ok,t12167_ok]
  decide +kernel
def t1813 : CertTree := (.branch false t5110 [(1,t5111),(2,t5112),(4,t5113),(7,t5114),(8,t5115),(9,t5116)])
theorem t1813_ok : checkTreeNode 12 85 6 [1,0,0,2,0,4,5,0,0,0,3] [] [] t1813 = true := by
  dsimp only [t1813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5110_ok,t5111_ok,t5112_ok,t5113_ok,t5114_ok,t5115_ok,t5116_ok]
  decide +kernel
def t1812 : CertTree := (.dual 10004 [(365,p 0x5d75d72ce614728839079a3082),(208,p 0x5d75d324e610728739069a3082),(104,p 0x2eba6890730739448e1882),(469,p 0x2eba678e730739438e1882),(937,p 0x174c842038a1082),(105,p 0xa5281084),(468,p 0x5294)] [])
theorem t1812_ok : checkTreeNode 12 85 6 [1,0,0,2,5,4,0,0,0,0,3] [] [] t1812 = true := by
  decide +kernel
def t1811 : CertTree := (.dual 10003 [(455,p 0x5d75d320e61e394818a3122082),(454,p 0x5d75d320e61e314814a3122082),(455,p 0x5d755320e61e314814a3122082),(303,p 0x2eba2890730d14a4122082),(151,p 0xa52839ce)] [])
theorem t1811_ok : checkTreeNode 12 85 6 [1,0,5,2,0,4,0,0,0,0,3] [] [] t1811 = true := by
  decide +kernel
def t1810 : CertTree := (.advance 0 2 t5109)
theorem t1810_ok : checkTreeNode 12 85 6 [1,5,0,2,0,4,0,0,0,0,3] [] [] t1810 = true := by
  dsimp only [t1810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5109_ok]
  decide +kernel
end Pure12L85
