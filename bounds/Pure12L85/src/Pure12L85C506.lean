import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208489 : CertTree := (.conflictDup 3 7 7 11)
theorem t208489_ok : checkTreeNode 12 85 16 [1,4,0,8,12,2,9,15,6,7,3] [] [] t208489 = true := by
  decide +kernel
def t208488 : CertTree := (.conflictDup 2 4 4 7)
theorem t208488_ok : checkTreeNode 12 85 16 [1,4,15,8,12,2,9,0,6,7,3] [] [] t208488 = true := by
  decide +kernel
def t208487 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208487_ok : checkTreeNode 12 85 16 [1,4,0,8,12,2,9,0,6,7,3] [15] [] t208487 = true := by
  decide +kernel
def t202415 : CertTree := (.conflictDup 4 6 8 11)
theorem t202415_ok : checkTreeNode 12 85 15 [1,4,0,8,14,2,9,12,6,7,3] [] [] t202415 = true := by
  decide +kernel
def t202414 : CertTree := (.conflictDup 1 3 7 9)
theorem t202414_ok : checkTreeNode 12 85 15 [1,4,14,8,0,2,9,12,6,7,3] [] [] t202414 = true := by
  decide +kernel
def t202413 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202413_ok : checkTreeNode 12 85 15 [1,4,0,8,0,2,9,12,6,7,3] [14] [] t202413 = true := by
  decide +kernel
def t202412 : CertTree := (.branch false t208487 [(2,t208488),(7,t208489)])
theorem t202412_ok : checkTreeNode 12 85 15 [1,4,0,8,12,2,9,0,6,7,3] [] [] t202412 = true := by
  dsimp only [t202412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208487_ok,t208488_ok,t208489_ok]
  decide +kernel
def t202411 : CertTree := (.conflictDup 5 7 8 11)
theorem t202411_ok : checkTreeNode 12 85 15 [1,4,0,8,9,2,14,12,6,7,3] [] [] t202411 = true := by
  decide +kernel
def t202410 : CertTree := (.conflictDup 1 3 7 9)
theorem t202410_ok : checkTreeNode 12 85 15 [1,4,14,8,9,2,0,12,6,7,3] [] [] t202410 = true := by
  decide +kernel
def t202409 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202409_ok : checkTreeNode 12 85 15 [1,4,0,8,9,2,0,12,6,7,3] [14] [] t202409 = true := by
  decide +kernel
def t202408 : CertTree := (.conflictDup 3 6 6 8)
theorem t202408_ok : checkTreeNode 12 85 15 [1,4,0,11,8,2,14,7,6,9,3] [] [] t202408 = true := by
  decide +kernel
def t202407 : CertTree := (.conflictDup 1 3 8 11)
theorem t202407_ok : checkTreeNode 12 85 15 [1,4,14,11,8,2,0,7,6,9,3] [] [] t202407 = true := by
  decide +kernel
def t202406 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202406_ok : checkTreeNode 12 85 15 [1,4,0,11,8,2,0,7,6,9,3] [14] [] t202406 = true := by
  decide +kernel
def t188688 : CertTree := (.branch false t202413 [(2,t202414),(4,t202415)])
theorem t188688_ok : checkTreeNode 12 85 14 [1,4,0,8,0,2,9,12,6,7,3] [] [] t188688 = true := by
  dsimp only [t188688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202413_ok,t202414_ok,t202415_ok]
  decide +kernel
def t188687 : CertTree := (.advance 4 6 t202412)
theorem t188687_ok : checkTreeNode 12 85 14 [1,4,0,8,12,2,9,0,6,7,3] [] [] t188687 = true := by
  dsimp only [t188687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202412_ok]
  decide +kernel
def t188686 : CertTree := (.branch false t202409 [(2,t202410),(6,t202411)])
theorem t188686_ok : checkTreeNode 12 85 14 [1,4,0,8,9,2,0,12,6,7,3] [] [] t188686 = true := by
  dsimp only [t188686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202409_ok,t202410_ok,t202411_ok]
  decide +kernel
def t188685 : CertTree := (.branch false t202406 [(2,t202407),(6,t202408)])
theorem t188685_ok : checkTreeNode 12 85 14 [1,4,0,11,8,2,0,7,6,9,3] [] [] t188685 = true := by
  dsimp only [t188685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202406_ok,t202407_ok,t202408_ok]
  decide +kernel
def t188684 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t188684_ok : checkTreeNode 12 85 14 [1,4,0,12,7,2,13,10,6,8,3] [] [] t188684 = true := by
  decide +kernel
def t188683 : CertTree := (.conflictDup 1 3 8 11)
theorem t188683_ok : checkTreeNode 12 85 14 [1,4,13,12,7,2,0,10,6,8,3] [] [] t188683 = true := by
  decide +kernel
def t188682 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188682_ok : checkTreeNode 12 85 14 [1,4,0,12,7,2,0,10,6,8,3] [13] [] t188682 = true := by
  decide +kernel
def t161842 : CertTree := (.conflictDup 5 7 7 9)
theorem t161842_ok : checkTreeNode 12 85 13 [1,4,0,0,9,2,12,8,6,7,3] [] [] t161842 = true := by
  decide +kernel
def t161841 : CertTree := (.conflictDup 3 5 7 10)
theorem t161841_ok : checkTreeNode 12 85 13 [1,4,0,12,9,2,0,8,6,7,3] [] [] t161841 = true := by
  decide +kernel
def t161840 : CertTree := (.conflictDup 1 3 8 11)
theorem t161840_ok : checkTreeNode 12 85 13 [1,4,12,0,9,2,0,8,6,7,3] [] [] t161840 = true := by
  decide +kernel
def t161839 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161839_ok : checkTreeNode 12 85 13 [1,4,0,0,9,2,0,8,6,7,3] [12] [] t161839 = true := by
  decide +kernel
def t161838 : CertTree := (.advance 8 10 t188688)
theorem t161838_ok : checkTreeNode 12 85 13 [1,4,0,8,0,2,9,12,6,7,3] [] [] t161838 = true := by
  dsimp only [t161838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188688_ok]
  decide +kernel
def t161837 : CertTree := (.advance 8 10 t188687)
theorem t161837_ok : checkTreeNode 12 85 13 [1,4,0,8,12,2,9,0,6,7,3] [] [] t161837 = true := by
  dsimp only [t161837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188687_ok]
  decide +kernel
def t161836 : CertTree := (.conflictDup 1 3 8 11)
theorem t161836_ok : checkTreeNode 12 85 13 [1,4,12,8,0,2,9,0,6,7,3] [] [] t161836 = true := by
  decide +kernel
def t161835 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161835_ok : checkTreeNode 12 85 13 [1,4,0,8,0,2,9,0,6,7,3] [12] [] t161835 = true := by
  decide +kernel
def t161834 : CertTree := (.advance 8 10 t188686)
theorem t161834_ok : checkTreeNode 12 85 13 [1,4,0,8,9,2,0,12,6,7,3] [] [] t161834 = true := by
  dsimp only [t161834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188686_ok]
  decide +kernel
def t161833 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t161833_ok : checkTreeNode 12 85 13 [1,4,0,8,9,2,12,0,6,7,3] [] [] t161833 = true := by
  decide +kernel
def t161832 : CertTree := (.conflictDup 1 3 8 11)
theorem t161832_ok : checkTreeNode 12 85 13 [1,4,12,8,9,2,0,0,6,7,3] [] [] t161832 = true := by
  decide +kernel
def t161831 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t161831_ok : checkTreeNode 12 85 13 [1,4,0,8,9,2,0,0,6,7,3] [12] [] t161831 = true := by
  decide +kernel
def t161830 : CertTree := (.advance 7 9 t188685)
theorem t161830_ok : checkTreeNode 12 85 13 [1,4,0,11,8,2,0,7,6,9,3] [] [] t161830 = true := by
  dsimp only [t161830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188685_ok]
  decide +kernel
def t161829 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t161829_ok : checkTreeNode 12 85 13 [1,4,0,10,0,2,7,12,6,8,3] [] [] t161829 = true := by
  decide +kernel
def t161828 : CertTree := (.conflictDup 4 6 8 10)
theorem t161828_ok : checkTreeNode 12 85 13 [1,4,0,10,12,2,7,0,6,8,3] [] [] t161828 = true := by
  decide +kernel
def t161827 : CertTree := (.conflictDup 0 3 8 11)
theorem t161827_ok : checkTreeNode 12 85 13 [1,4,12,10,0,2,7,0,6,8,3] [] [] t161827 = true := by
  decide +kernel
def t161826 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161826_ok : checkTreeNode 12 85 13 [1,4,0,10,0,2,7,0,6,8,3] [12] [] t161826 = true := by
  decide +kernel
def t161825 : CertTree := (.conflictDup 5 7 8 10)
theorem t161825_ok : checkTreeNode 12 85 13 [1,4,0,0,7,2,12,10,6,8,3] [] [] t161825 = true := by
  decide +kernel
def t161824 : CertTree := (.branch false t188682 [(2,t188683),(6,t188684)])
theorem t161824_ok : checkTreeNode 12 85 13 [1,4,0,12,7,2,0,10,6,8,3] [] [] t161824 = true := by
  dsimp only [t161824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188682_ok,t188683_ok,t188684_ok]
  decide +kernel
def t161823 : CertTree := (.conflictDup 0 3 8 11)
theorem t161823_ok : checkTreeNode 12 85 13 [1,4,12,0,7,2,0,10,6,8,3] [] [] t161823 = true := by
  decide +kernel
def t161822 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161822_ok : checkTreeNode 12 85 13 [1,4,0,0,7,2,0,10,6,8,3] [12] [] t161822 = true := by
  decide +kernel
def t161821 : CertTree := (.conflictDup 5 7 7 9)
theorem t161821_ok : checkTreeNode 12 85 13 [1,4,0,11,7,2,12,8,6,10,3] [] [] t161821 = true := by
  decide +kernel
def t161820 : CertTree := (.conflictDup 1 3 8 10)
theorem t161820_ok : checkTreeNode 12 85 13 [1,4,12,11,7,2,0,8,6,10,3] [] [] t161820 = true := by
  decide +kernel
def t161819 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161819_ok : checkTreeNode 12 85 13 [1,4,0,11,7,2,0,8,6,10,3] [12] [] t161819 = true := by
  decide +kernel
def t123773 : CertTree := (.branch false t161839 [(2,t161840),(3,t161841),(6,t161842)])
theorem t123773_ok : checkTreeNode 12 85 12 [1,4,0,0,9,2,0,8,6,7,3] [] [] t123773 = true := by
  dsimp only [t123773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161839_ok,t161840_ok,t161841_ok,t161842_ok]
  decide +kernel
def t123772 : CertTree := (.conflictDup 5 7 8 10)
theorem t123772_ok : checkTreeNode 12 85 12 [1,4,0,9,0,2,11,8,6,7,3] [] [] t123772 = true := by
  decide +kernel
def t123771 : CertTree := (.conflictDup 4 6 8 10)
theorem t123771_ok : checkTreeNode 12 85 12 [1,4,0,9,11,2,0,8,6,7,3] [] [] t123771 = true := by
  decide +kernel
def t123770 : CertTree := (.conflictDup 0 3 8 11)
theorem t123770_ok : checkTreeNode 12 85 12 [1,4,11,9,0,2,0,8,6,7,3] [] [] t123770 = true := by
  decide +kernel
def t123769 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123769_ok : checkTreeNode 12 85 12 [1,4,0,9,0,2,0,8,6,7,3] [11] [] t123769 = true := by
  decide +kernel
def t123768 : CertTree := (.conflictDup 5 7 8 10)
theorem t123768_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,11,9,6,7,3] [] [] t123768 = true := by
  decide +kernel
def t123767 : CertTree := (.conflictDup 4 6 8 10)
theorem t123767_ok : checkTreeNode 12 85 12 [1,4,0,8,11,2,0,9,6,7,3] [] [] t123767 = true := by
  decide +kernel
def t123766 : CertTree := (.conflictDup 0 3 8 11)
theorem t123766_ok : checkTreeNode 12 85 12 [1,4,11,8,0,2,0,9,6,7,3] [] [] t123766 = true := by
  decide +kernel
def t123765 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123765_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,0,9,6,7,3] [11] [] t123765 = true := by
  decide +kernel
def t123764 : CertTree := (.branch false t161835 [(2,t161836),(4,t161837),(7,t161838)])
theorem t123764_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,9,0,6,7,3] [] [] t123764 = true := by
  dsimp only [t123764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161835_ok,t161836_ok,t161837_ok,t161838_ok]
  decide +kernel
def t123763 : CertTree := (.branch false t161831 [(2,t161832),(6,t161833),(7,t161834)])
theorem t123763_ok : checkTreeNode 12 85 12 [1,4,0,8,9,2,0,0,6,7,3] [] [] t123763 = true := by
  dsimp only [t123763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161831_ok,t161832_ok,t161833_ok,t161834_ok]
  decide +kernel
def t123762 : CertTree := (.conflictDup 6 8 8 11)
theorem t123762_ok : checkTreeNode 12 85 12 [1,4,0,0,8,2,11,7,6,9,3] [] [] t123762 = true := by
  decide +kernel
def t123761 : CertTree := (.advance 9 11 t161830)
theorem t123761_ok : checkTreeNode 12 85 12 [1,4,0,11,8,2,0,7,6,9,3] [] [] t123761 = true := by
  dsimp only [t123761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161830_ok]
  decide +kernel
def t123760 : CertTree := (.conflictDup 1 3 8 10)
theorem t123760_ok : checkTreeNode 12 85 12 [1,4,11,0,8,2,0,7,6,9,3] [] [] t123760 = true := by
  decide +kernel
def t123759 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123759_ok : checkTreeNode 12 85 12 [1,4,0,0,8,2,0,7,6,9,3] [11] [] t123759 = true := by
  decide +kernel
def t123758 : CertTree := (.conflictDup 3 5 8 10)
theorem t123758_ok : checkTreeNode 12 85 12 [1,4,0,9,8,2,0,7,6,11,3] [] [] t123758 = true := by
  decide +kernel
def t123757 : CertTree := (.conflictDup 5 7 7 9)
theorem t123757_ok : checkTreeNode 12 85 12 [1,4,0,9,8,2,11,7,6,0,3] [] [] t123757 = true := by
  decide +kernel
def t123756 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t123756_ok : checkTreeNode 12 85 12 [1,4,11,9,8,2,0,7,6,0,3] [] [] t123756 = true := by
  decide +kernel
def t123755 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t123755_ok : checkTreeNode 12 85 12 [1,4,0,9,8,2,0,7,6,0,3] [11] [] t123755 = true := by
  decide +kernel
def t123754 : CertTree := (.branch false t161826 [(2,t161827),(4,t161828),(7,t161829)])
theorem t123754_ok : checkTreeNode 12 85 12 [1,4,0,10,0,2,7,0,6,8,3] [] [] t123754 = true := by
  dsimp only [t123754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161826_ok,t161827_ok,t161828_ok,t161829_ok]
  decide +kernel
def t123753 : CertTree := (.conflictDup 4 7 8 10)
theorem t123753_ok : checkTreeNode 12 85 12 [1,4,0,0,8,2,7,0,6,11,3] [] [] t123753 = true := by
  decide +kernel
def t123752 : CertTree := (.conflictDup 4 7 7 9)
theorem t123752_ok : checkTreeNode 12 85 12 [1,4,0,0,8,2,7,11,6,0,3] [] [] t123752 = true := by
  decide +kernel
def t123751 : CertTree := (.dual 4999 [(294,p 0xb96a4972d0716830a4144a083c718838c2),(1765,p 0x5294)] [])
theorem t123751_ok : checkTreeNode 12 85 12 [1,4,0,11,8,2,7,0,6,0,3] [] [] t123751 = true := by
  decide +kernel
def t123750 : CertTree := (.dual 9999 [(504,p 0xb96a4972d0716830a41488e41872083902),(168,p 0x5cb52499083884182108),(1261,p 0xb94a4884202108)] [])
theorem t123750_ok : checkTreeNode 12 85 12 [1,4,11,0,8,2,7,0,6,0,3] [] [] t123750 = true := by
  decide +kernel
def t123749 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t123749_ok : checkTreeNode 12 85 12 [1,4,0,0,8,2,7,0,6,0,3] [11] [] t123749 = true := by
  decide +kernel
def t123748 : CertTree := (.dual 10000 [(741,p 0x22394824418820c2),(740,p 0x1e314824418820c2),(371,p 0x394a1c318818c2)] [])
theorem t123748_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,7,11,6,10,3] [] [] t123748 = true := by
  decide +kernel
def t123747 : CertTree := (.conflictDup 4 6 9 11)
theorem t123747_ok : checkTreeNode 12 85 12 [1,4,0,8,11,2,7,0,6,10,3] [] [] t123747 = true := by
  decide +kernel
def t123746 : CertTree := (.conflictDup 2 4 8 11)
theorem t123746_ok : checkTreeNode 12 85 12 [1,4,11,8,0,2,7,0,6,10,3] [] [] t123746 = true := by
  decide +kernel
def t123745 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123745_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,7,0,6,10,3] [11] [] t123745 = true := by
  decide +kernel
def t123744 : CertTree := (.branch false t161822 [(2,t161823),(3,t161824),(6,t161825)])
theorem t123744_ok : checkTreeNode 12 85 12 [1,4,0,0,7,2,0,10,6,8,3] [] [] t123744 = true := by
  dsimp only [t123744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161822_ok,t161823_ok,t161824_ok,t161825_ok]
  decide +kernel
def t123743 : CertTree := (.conflictDup 5 7 9 11)
theorem t123743_ok : checkTreeNode 12 85 12 [1,4,0,0,7,2,11,8,6,10,3] [] [] t123743 = true := by
  decide +kernel
def t123742 : CertTree := (.branch false t161819 [(2,t161820),(6,t161821)])
theorem t123742_ok : checkTreeNode 12 85 12 [1,4,0,11,7,2,0,8,6,10,3] [] [] t123742 = true := by
  dsimp only [t123742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161819_ok,t161820_ok,t161821_ok]
  decide +kernel
def t123741 : CertTree := (.conflictDup 0 3 8 10)
theorem t123741_ok : checkTreeNode 12 85 12 [1,4,11,0,7,2,0,8,6,10,3] [] [] t123741 = true := by
  decide +kernel
def t123740 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123740_ok : checkTreeNode 12 85 12 [1,4,0,0,7,2,0,8,6,10,3] [11] [] t123740 = true := by
  decide +kernel
def t123739 : CertTree := (.conflictDup 7 9 9 11)
theorem t123739_ok : checkTreeNode 12 85 12 [1,4,0,10,7,2,0,8,6,11,3] [] [] t123739 = true := by
  decide +kernel
def t123738 : CertTree := (.conflictDup 3 6 6 8)
theorem t123738_ok : checkTreeNode 12 85 12 [1,4,0,10,7,2,11,8,6,0,3] [] [] t123738 = true := by
  decide +kernel
def t123737 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t123737_ok : checkTreeNode 12 85 12 [1,4,11,10,7,2,0,8,6,0,3] [] [] t123737 = true := by
  decide +kernel
def t123736 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t123736_ok : checkTreeNode 12 85 12 [1,4,0,10,7,2,0,8,6,0,3] [11] [] t123736 = true := by
  decide +kernel
def t123735 : CertTree := (.conflictDup 3 6 7 9)
theorem t123735_ok : checkTreeNode 12 85 12 [1,4,0,8,7,2,0,11,6,10,3] [] [] t123735 = true := by
  decide +kernel
def t123734 : CertTree := (.conflictDup 5 7 9 11)
theorem t123734_ok : checkTreeNode 12 85 12 [1,4,0,8,7,2,11,0,6,10,3] [] [] t123734 = true := by
  decide +kernel
def t123733 : CertTree := (.conflictDup 2 4 8 11)
theorem t123733_ok : checkTreeNode 12 85 12 [1,4,11,8,7,2,0,0,6,10,3] [] [] t123733 = true := by
  decide +kernel
def t123732 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t123732_ok : checkTreeNode 12 85 12 [1,4,0,8,7,2,0,0,6,10,3] [11] [] t123732 = true := by
  decide +kernel
def t123731 : CertTree := (.dual 10002 [(333,p 0x1e394824418820c2),(1334,p 0x1e314824418820c2),(333,p 0x1a3148)] [])
theorem t123731_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,8,11,6,9,3] [] [] t123731 = true := by
  decide +kernel
def t123730 : CertTree := (.conflictDup 3 5 8 11)
theorem t123730_ok : checkTreeNode 12 85 12 [1,4,0,7,11,2,8,0,6,9,3] [] [] t123730 = true := by
  decide +kernel
def t123729 : CertTree := (.conflictDup 2 4 8 11)
theorem t123729_ok : checkTreeNode 12 85 12 [1,4,11,7,0,2,8,0,6,9,3] [] [] t123729 = true := by
  decide +kernel
def t123728 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123728_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,8,0,6,9,3] [11] [] t123728 = true := by
  decide +kernel
def t86736 : CertTree := (.advance 4 6 t123773)
theorem t86736_ok : checkTreeNode 12 85 11 [1,4,0,0,9,2,0,8,6,7,3] [] [] t86736 = true := by
  dsimp only [t86736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123773_ok]
  decide +kernel
def t86735 : CertTree := (.branch false t123769 [(2,t123770),(4,t123771),(6,t123772)])
theorem t86735_ok : checkTreeNode 12 85 11 [1,4,0,9,0,2,0,8,6,7,3] [] [] t86735 = true := by
  dsimp only [t86735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123769_ok,t123770_ok,t123771_ok,t123772_ok]
  decide +kernel
def t86734 : CertTree := (.branch false t123765 [(2,t123766),(4,t123767),(6,t123768)])
theorem t86734_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,0,9,6,7,3] [] [] t86734 = true := by
  dsimp only [t86734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123765_ok,t123766_ok,t123767_ok,t123768_ok]
  decide +kernel
def t86733 : CertTree := (.advance 5 7 t123764)
theorem t86733_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,9,0,6,7,3] [] [] t86733 = true := by
  dsimp only [t86733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123764_ok]
  decide +kernel
def t86732 : CertTree := (.advance 4 6 t123763)
theorem t86732_ok : checkTreeNode 12 85 11 [1,4,0,8,9,2,0,0,6,7,3] [] [] t86732 = true := by
  dsimp only [t86732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123763_ok]
  decide +kernel
def t86731 : CertTree := (.conflictDup 6 8 8 11)
theorem t86731_ok : checkTreeNode 12 85 11 [1,4,0,9,0,2,10,7,6,8,3] [] [] t86731 = true := by
  decide +kernel
def t86730 : CertTree := (.conflictDup 3 6 7 10)
theorem t86730_ok : checkTreeNode 12 85 11 [1,4,0,9,10,2,0,7,6,8,3] [] [] t86730 = true := by
  decide +kernel
def t86729 : CertTree := (.conflictDup 1 3 8 10)
theorem t86729_ok : checkTreeNode 12 85 11 [1,4,10,9,0,2,0,7,6,8,3] [] [] t86729 = true := by
  decide +kernel
def t86728 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86728_ok : checkTreeNode 12 85 11 [1,4,0,9,0,2,0,7,6,8,3] [10] [] t86728 = true := by
  decide +kernel
def t86727 : CertTree := (.branch false t123759 [(2,t123760),(3,t123761),(6,t123762)])
theorem t86727_ok : checkTreeNode 12 85 11 [1,4,0,0,8,2,0,7,6,9,3] [] [] t86727 = true := by
  dsimp only [t86727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123759_ok,t123760_ok,t123761_ok,t123762_ok]
  decide +kernel
def t86726 : CertTree := (.branch false t123755 [(2,t123756),(6,t123757),(9,t123758)])
theorem t86726_ok : checkTreeNode 12 85 11 [1,4,0,9,8,2,0,7,6,0,3] [] [] t86726 = true := by
  dsimp only [t86726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123755_ok,t123756_ok,t123757_ok,t123758_ok]
  decide +kernel
def t86725 : CertTree := (.conflictDup 5 7 9 11)
theorem t86725_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,10,7,6,9,3] [] [] t86725 = true := by
  decide +kernel
def t86724 : CertTree := (.conflictDup 4 6 9 11)
theorem t86724_ok : checkTreeNode 12 85 11 [1,4,0,8,10,2,0,7,6,9,3] [] [] t86724 = true := by
  decide +kernel
def t86723 : CertTree := (.conflictDup 2 4 8 11)
theorem t86723_ok : checkTreeNode 12 85 11 [1,4,10,8,0,2,0,7,6,9,3] [] [] t86723 = true := by
  decide +kernel
def t86722 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86722_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,0,7,6,9,3] [10] [] t86722 = true := by
  decide +kernel
def t86721 : CertTree := (.conflictDup 7 9 9 11)
theorem t86721_ok : checkTreeNode 12 85 11 [1,4,0,8,9,2,0,7,6,10,3] [] [] t86721 = true := by
  decide +kernel
def t86720 : CertTree := (.conflictDup 3 5 6 8)
theorem t86720_ok : checkTreeNode 12 85 11 [1,4,0,8,9,2,10,7,6,0,3] [] [] t86720 = true := by
  decide +kernel
def t86719 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t86719_ok : checkTreeNode 12 85 11 [1,4,10,8,9,2,0,7,6,0,3] [] [] t86719 = true := by
  decide +kernel
def t86718 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t86718_ok : checkTreeNode 12 85 11 [1,4,0,8,9,2,0,7,6,0,3] [10] [] t86718 = true := by
  decide +kernel
def t86717 : CertTree := (.conflictDup 6 8 8 11)
theorem t86717_ok : checkTreeNode 12 85 11 [1,4,0,0,0,2,7,10,6,8,3] [] [] t86717 = true := by
  decide +kernel
def t86716 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t86716_ok : checkTreeNode 12 85 11 [1,4,0,0,10,2,7,0,6,8,3] [] [] t86716 = true := by
  decide +kernel
def t86715 : CertTree := (.advance 9 11 t123754)
theorem t86715_ok : checkTreeNode 12 85 11 [1,4,0,10,0,2,7,0,6,8,3] [] [] t86715 = true := by
  dsimp only [t86715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123754_ok]
  decide +kernel
def t86714 : CertTree := (.conflictDup 1 3 8 10)
theorem t86714_ok : checkTreeNode 12 85 11 [1,4,10,0,0,2,7,0,6,8,3] [] [] t86714 = true := by
  decide +kernel
def t86713 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t86713_ok : checkTreeNode 12 85 11 [1,4,0,0,0,2,7,0,6,8,3] [10] [] t86713 = true := by
  decide +kernel
def t86712 : CertTree := (.branch false t123749 [(2,t123750),(3,t123751),(7,t123752),(9,t123753)])
theorem t86712_ok : checkTreeNode 12 85 11 [1,4,0,0,8,2,7,0,6,0,3] [] [] t86712 = true := by
  dsimp only [t86712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123749_ok,t123750_ok,t123751_ok,t123752_ok,t123753_ok]
  decide +kernel
def t86711 : CertTree := (.branch false t123745 [(2,t123746),(4,t123747),(7,t123748)])
theorem t86711_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,7,0,6,10,3] [] [] t86711 = true := by
  dsimp only [t86711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123745_ok,t123746_ok,t123747_ok,t123748_ok]
  decide +kernel
def t86710 : CertTree := (.dual 10003 [(556,p 0x2e5a922d4822414824418820c2),(1111,p 0x2e5a922d481e314824418820c2)] [])
theorem t86710_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,7,10,6,0,3] [] [] t86710 = true := by
  decide +kernel
def t86709 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2)] [])
theorem t86709_ok : checkTreeNode 12 85 11 [1,4,0,8,10,2,7,0,6,0,3] [] [] t86709 = true := by
  decide +kernel
def t86708 : CertTree := (.dual 10 [(1,p 0x172d49264a0e25061e3148),(1,p 0x172d4926420e21061e3148)] [])
theorem t86708_ok : checkTreeNode 12 85 11 [1,4,10,8,0,2,7,0,6,0,3] [] [] t86708 = true := by
  decide +kernel
def t86707 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t86707_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,7,0,6,0,3] [10] [] t86707 = true := by
  decide +kernel
def t86706 : CertTree := (.conflictDup 0 3 9 11)
theorem t86706_ok : checkTreeNode 12 85 11 [1,4,8,0,0,2,7,0,6,10,3] [] [] t86706 = true := by
  decide +kernel
def t86705 : CertTree := (.dual 10001 [(127,p 0xb96a48b5205a8e2d462a98e41872083902),(126,p 0xb96a48b5205a8e2d462678c41862083102),(253,p 0x2e5a922d481e68a41842082102),(633,p 0x2e5a922d481e68841842082102),(507,p 0x172d491a2108)] [])
theorem t86705_ok : checkTreeNode 12 85 11 [1,4,8,0,0,2,7,10,6,0,3] [] [] t86705 = true := by
  decide +kernel
def t86704 : CertTree := (.conflictDup 1 3 4 6)
theorem t86704_ok : checkTreeNode 12 85 11 [1,4,8,0,10,2,7,0,6,0,3] [] [] t86704 = true := by
  decide +kernel
def t86703 : CertTree := (.dual 10 [(1,p 0x172d49264a0e25061e3148),(1,p 0x172d4926420e21061e3148)] [])
theorem t86703_ok : checkTreeNode 12 85 11 [1,4,8,10,0,2,7,0,6,0,3] [] [] t86703 = true := by
  decide +kernel
def t86702 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t86702_ok : checkTreeNode 12 85 11 [1,4,8,0,0,2,7,0,6,0,3] [10] [] t86702 = true := by
  decide +kernel
def t86701 : CertTree := (.advance 9 11 t123744)
theorem t86701_ok : checkTreeNode 12 85 11 [1,4,0,0,7,2,0,10,6,8,3] [] [] t86701 = true := by
  dsimp only [t86701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123744_ok]
  decide +kernel
def t86700 : CertTree := (.dual 10000 [(1111,p 0x990838d1c318818c2),(1111,p 0x12840d1c318818c2),(1111,p 0x1284091c318818c2),(2223,p 0x84202108)] [])
theorem t86700_ok : checkTreeNode 12 85 11 [1,4,0,0,7,2,10,0,6,8,3] [] [] t86700 = true := by
  decide +kernel
def t86699 : CertTree := (.conflictDup 3 5 8 11)
theorem t86699_ok : checkTreeNode 12 85 11 [1,4,0,10,7,2,0,0,6,8,3] [] [] t86699 = true := by
  decide +kernel
def t86698 : CertTree := (.conflictDup 1 3 8 10)
theorem t86698_ok : checkTreeNode 12 85 11 [1,4,10,0,7,2,0,0,6,8,3] [] [] t86698 = true := by
  decide +kernel
def t86697 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t86697_ok : checkTreeNode 12 85 11 [1,4,0,0,7,2,0,0,6,8,3] [10] [] t86697 = true := by
  decide +kernel
def t86696 : CertTree := (.branch false t123740 [(2,t123741),(3,t123742),(6,t123743)])
theorem t86696_ok : checkTreeNode 12 85 11 [1,4,0,0,7,2,0,8,6,10,3] [] [] t86696 = true := by
  dsimp only [t86696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123740_ok,t123741_ok,t123742_ok,t123743_ok]
  decide +kernel
def t86695 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t86695_ok : checkTreeNode 12 85 11 [1,4,0,0,7,2,10,8,6,0,3] [] [] t86695 = true := by
  decide +kernel
def t86694 : CertTree := (.branch false t123736 [(2,t123737),(6,t123738),(9,t123739)])
theorem t86694_ok : checkTreeNode 12 85 11 [1,4,0,10,7,2,0,8,6,0,3] [] [] t86694 = true := by
  dsimp only [t86694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123736_ok,t123737_ok,t123738_ok,t123739_ok]
  decide +kernel
def t86693 : CertTree := (.conflictDup 1 3 7 9)
theorem t86693_ok : checkTreeNode 12 85 11 [1,4,10,0,7,2,0,8,6,0,3] [] [] t86693 = true := by
  decide +kernel
def t86692 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t86692_ok : checkTreeNode 12 85 11 [1,4,0,0,7,2,0,8,6,0,3] [10] [] t86692 = true := by
  decide +kernel
def t86691 : CertTree := (.branch false t123732 [(2,t123733),(6,t123734),(7,t123735)])
theorem t86691_ok : checkTreeNode 12 85 11 [1,4,0,8,7,2,0,0,6,10,3] [] [] t86691 = true := by
  dsimp only [t86691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123732_ok,t123733_ok,t123734_ok,t123735_ok]
  decide +kernel
def t86690 : CertTree := (.dual 9997 [(625,p 0xb96a48b520b92730939441c834618830c2),(208,p 0xb96a48b520992730839439c834618830c2)] [])
theorem t86690_ok : checkTreeNode 12 85 11 [1,4,0,8,7,2,0,10,6,0,3] [] [] t86690 = true := by
  decide +kernel
def t86689 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2)] [])
theorem t86689_ok : checkTreeNode 12 85 11 [1,4,0,8,7,2,10,0,6,0,3] [] [] t86689 = true := by
  decide +kernel
def t86688 : CertTree := (.conflictDup 0 3 3 5)
theorem t86688_ok : checkTreeNode 12 85 11 [1,4,10,8,7,2,0,0,6,0,3] [] [] t86688 = true := by
  decide +kernel
def t86687 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t86687_ok : checkTreeNode 12 85 11 [1,4,0,8,7,2,0,0,6,0,3] [10] [] t86687 = true := by
  decide +kernel
def t86686 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t86686_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,10,9,6,8,3] [] [] t86686 = true := by
  decide +kernel
def t86685 : CertTree := (.conflictDup 3 5 8 11)
theorem t86685_ok : checkTreeNode 12 85 11 [1,4,0,7,10,2,0,9,6,8,3] [] [] t86685 = true := by
  decide +kernel
def t86684 : CertTree := (.conflictDup 2 4 8 11)
theorem t86684_ok : checkTreeNode 12 85 11 [1,4,10,7,0,2,0,9,6,8,3] [] [] t86684 = true := by
  decide +kernel
def t86683 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86683_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,0,9,6,8,3] [10] [] t86683 = true := by
  decide +kernel
def t86682 : CertTree := (.conflictDup 5 7 9 11)
theorem t86682_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,10,8,6,9,3] [] [] t86682 = true := by
  decide +kernel
def t86681 : CertTree := (.conflictDup 4 6 9 11)
theorem t86681_ok : checkTreeNode 12 85 11 [1,4,0,7,10,2,0,8,6,9,3] [] [] t86681 = true := by
  decide +kernel
def t86680 : CertTree := (.conflictDup 0 3 8 10)
theorem t86680_ok : checkTreeNode 12 85 11 [1,4,10,7,0,2,0,8,6,9,3] [] [] t86680 = true := by
  decide +kernel
def t86679 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86679_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,0,8,6,9,3] [10] [] t86679 = true := by
  decide +kernel
def t86678 : CertTree := (.conflictDup 3 5 8 10)
theorem t86678_ok : checkTreeNode 12 85 11 [1,4,0,7,9,2,0,8,6,10,3] [] [] t86678 = true := by
  decide +kernel
def t86677 : CertTree := (.conflictDup 3 6 6 8)
theorem t86677_ok : checkTreeNode 12 85 11 [1,4,0,7,9,2,10,8,6,0,3] [] [] t86677 = true := by
  decide +kernel
def t86676 : CertTree := (.conflictDup 1 3 7 9)
theorem t86676_ok : checkTreeNode 12 85 11 [1,4,10,7,9,2,0,8,6,0,3] [] [] t86676 = true := by
  decide +kernel
def t86675 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t86675_ok : checkTreeNode 12 85 11 [1,4,0,7,9,2,0,8,6,0,3] [10] [] t86675 = true := by
  decide +kernel
def t86674 : CertTree := (.branch false t123728 [(2,t123729),(4,t123730),(7,t123731)])
theorem t86674_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,8,0,6,9,3] [] [] t86674 = true := by
  dsimp only [t86674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123728_ok,t123729_ok,t123730_ok,t123731_ok]
  decide +kernel
def t50834 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t50834_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,9,8,6,7,3] [] [] t50834 = true := by
  decide +kernel
def t50833 : CertTree := (.advance 9 11 t86736)
theorem t50833_ok : checkTreeNode 12 85 10 [1,4,0,0,9,2,0,8,6,7,3] [] [] t50833 = true := by
  dsimp only [t50833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86736_ok]
  decide +kernel
def t50832 : CertTree := (.advance 9 11 t86735)
theorem t50832_ok : checkTreeNode 12 85 10 [1,4,0,9,0,2,0,8,6,7,3] [] [] t50832 = true := by
  dsimp only [t50832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86735_ok]
  decide +kernel
def t50831 : CertTree := (.conflictDup 1 3 8 10)
theorem t50831_ok : checkTreeNode 12 85 10 [1,4,9,0,0,2,0,8,6,7,3] [] [] t50831 = true := by
  decide +kernel
def t50830 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t50830_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,0,8,6,7,3] [9] [] t50830 = true := by
  decide +kernel
def t50829 : CertTree := (.advance 9 11 t86734)
theorem t50829_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,0,9,6,7,3] [] [] t50829 = true := by
  dsimp only [t50829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86734_ok]
  decide +kernel
def t50828 : CertTree := (.advance 9 11 t86733)
theorem t50828_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,9,0,6,7,3] [] [] t50828 = true := by
  dsimp only [t50828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86733_ok]
  decide +kernel
def t50827 : CertTree := (.advance 9 11 t86732)
theorem t50827_ok : checkTreeNode 12 85 10 [1,4,0,8,9,2,0,0,6,7,3] [] [] t50827 = true := by
  dsimp only [t50827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86732_ok]
  decide +kernel
def t50826 : CertTree := (.conflictDup 1 3 8 10)
theorem t50826_ok : checkTreeNode 12 85 10 [1,4,9,8,0,2,0,0,6,7,3] [] [] t50826 = true := by
  decide +kernel
def t50825 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50825_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,0,0,6,7,3] [9] [] t50825 = true := by
  decide +kernel
def t50824 : CertTree := (.conflictDup 5 7 9 11)
theorem t50824_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,9,7,6,8,3] [] [] t50824 = true := by
  decide +kernel
def t50823 : CertTree := (.conflictDup 4 6 9 11)
theorem t50823_ok : checkTreeNode 12 85 10 [1,4,0,0,9,2,0,7,6,8,3] [] [] t50823 = true := by
  decide +kernel
def t50822 : CertTree := (.branch false t86728 [(2,t86729),(4,t86730),(6,t86731)])
theorem t50822_ok : checkTreeNode 12 85 10 [1,4,0,9,0,2,0,7,6,8,3] [] [] t50822 = true := by
  dsimp only [t50822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86728_ok,t86729_ok,t86730_ok,t86731_ok]
  decide +kernel
def t50821 : CertTree := (.conflictDup 0 3 8 10)
theorem t50821_ok : checkTreeNode 12 85 10 [1,4,9,0,0,2,0,7,6,8,3] [] [] t50821 = true := by
  decide +kernel
def t50820 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t50820_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,0,7,6,8,3] [9] [] t50820 = true := by
  decide +kernel
def t50819 : CertTree := (.advance 4 6 t86727)
theorem t50819_ok : checkTreeNode 12 85 10 [1,4,0,0,8,2,0,7,6,9,3] [] [] t50819 = true := by
  dsimp only [t50819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86727_ok]
  decide +kernel
def t50818 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t50818_ok : checkTreeNode 12 85 10 [1,4,0,0,8,2,9,7,6,0,3] [] [] t50818 = true := by
  decide +kernel
def t50817 : CertTree := (.advance 4 6 t86726)
theorem t50817_ok : checkTreeNode 12 85 10 [1,4,0,9,8,2,0,7,6,0,3] [] [] t50817 = true := by
  dsimp only [t50817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86726_ok]
  decide +kernel
def t50816 : CertTree := (.conflictDup 1 3 7 9)
theorem t50816_ok : checkTreeNode 12 85 10 [1,4,9,0,8,2,0,7,6,0,3] [] [] t50816 = true := by
  decide +kernel
def t50815 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t50815_ok : checkTreeNode 12 85 10 [1,4,0,0,8,2,0,7,6,0,3] [9] [] t50815 = true := by
  decide +kernel
def t50814 : CertTree := (.branch false t86722 [(2,t86723),(4,t86724),(6,t86725)])
theorem t50814_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,0,7,6,9,3] [] [] t50814 = true := by
  dsimp only [t50814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86722_ok,t86723_ok,t86724_ok,t86725_ok]
  decide +kernel
def t50813 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50813_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,9,7,6,0,3] [] [] t50813 = true := by
  decide +kernel
def t50812 : CertTree := (.branch false t86718 [(2,t86719),(6,t86720),(9,t86721)])
theorem t50812_ok : checkTreeNode 12 85 10 [1,4,0,8,9,2,0,7,6,0,3] [] [] t50812 = true := by
  dsimp only [t50812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86718_ok,t86719_ok,t86720_ok,t86721_ok]
  decide +kernel
def t50811 : CertTree := (.conflictDup 1 3 7 9)
theorem t50811_ok : checkTreeNode 12 85 10 [1,4,9,8,0,2,0,7,6,0,3] [] [] t50811 = true := by
  decide +kernel
def t50810 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t50810_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,0,7,6,0,3] [9] [] t50810 = true := by
  decide +kernel
def t50809 : CertTree := (.branch false t86713 [(2,t86714),(3,t86715),(4,t86716),(7,t86717)])
theorem t50809_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,7,0,6,8,3] [] [] t50809 = true := by
  dsimp only [t50809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86713_ok,t86714_ok,t86715_ok,t86716_ok,t86717_ok]
  decide +kernel
def t50808 : CertTree := (.advance 4 6 t86712)
theorem t50808_ok : checkTreeNode 12 85 10 [1,4,0,0,8,2,7,0,6,0,3] [] [] t50808 = true := by
  dsimp only [t50808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86712_ok]
  decide +kernel
def t50807 : CertTree := (.branch false t86707 [(2,t86708),(4,t86709),(7,t86710),(9,t86711)])
theorem t50807_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,7,0,6,0,3] [] [] t50807 = true := by
  dsimp only [t50807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86707_ok,t86708_ok,t86709_ok,t86710_ok,t86711_ok]
  decide +kernel
def t50806 : CertTree := (.branch false t86702 [(3,t86703),(4,t86704),(7,t86705),(9,t86706)])
theorem t50806_ok : checkTreeNode 12 85 10 [1,4,8,0,0,2,7,0,6,0,3] [] [] t50806 = true := by
  dsimp only [t50806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86702_ok,t86703_ok,t86704_ok,t86705_ok,t86706_ok]
  decide +kernel
def t50805 : CertTree := (.branch false t86697 [(2,t86698),(3,t86699),(6,t86700),(7,t86701)])
theorem t50805_ok : checkTreeNode 12 85 10 [1,4,0,0,7,2,0,0,6,8,3] [] [] t50805 = true := by
  dsimp only [t50805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86697_ok,t86698_ok,t86699_ok,t86700_ok,t86701_ok]
  decide +kernel
def t50804 : CertTree := (.branch false t86692 [(2,t86693),(3,t86694),(6,t86695),(9,t86696)])
theorem t50804_ok : checkTreeNode 12 85 10 [1,4,0,0,7,2,0,8,6,0,3] [] [] t50804 = true := by
  dsimp only [t50804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86692_ok,t86693_ok,t86694_ok,t86695_ok,t86696_ok]
  decide +kernel
def t50803 : CertTree := (.branch false t86687 [(2,t86688),(6,t86689),(7,t86690),(9,t86691)])
theorem t50803_ok : checkTreeNode 12 85 10 [1,4,0,8,7,2,0,0,6,0,3] [] [] t50803 = true := by
  dsimp only [t50803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86687_ok,t86688_ok,t86689_ok,t86690_ok,t86691_ok]
  decide +kernel
def t50802 : CertTree := (.branch false t86683 [(2,t86684),(4,t86685),(6,t86686)])
theorem t50802_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,0,9,6,8,3] [] [] t50802 = true := by
  dsimp only [t50802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86683_ok,t86684_ok,t86685_ok,t86686_ok]
  decide +kernel
def t50801 : CertTree := (.conflictDup 5 7 9 11)
theorem t50801_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,9,0,6,8,3] [] [] t50801 = true := by
  decide +kernel
def t50800 : CertTree := (.conflictDup 4 6 9 11)
theorem t50800_ok : checkTreeNode 12 85 10 [1,4,0,7,9,2,0,0,6,8,3] [] [] t50800 = true := by
  decide +kernel
def t50799 : CertTree := (.conflictDup 0 3 8 10)
theorem t50799_ok : checkTreeNode 12 85 10 [1,4,9,7,0,2,0,0,6,8,3] [] [] t50799 = true := by
  decide +kernel
def t50798 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50798_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,0,0,6,8,3] [9] [] t50798 = true := by
  decide +kernel
def t50797 : CertTree := (.branch false t86679 [(2,t86680),(4,t86681),(6,t86682)])
theorem t50797_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,0,8,6,9,3] [] [] t50797 = true := by
  dsimp only [t50797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86679_ok,t86680_ok,t86681_ok,t86682_ok]
  decide +kernel
def t50796 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50796_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,9,8,6,0,3] [] [] t50796 = true := by
  decide +kernel
def t50795 : CertTree := (.branch false t86675 [(2,t86676),(6,t86677),(9,t86678)])
theorem t50795_ok : checkTreeNode 12 85 10 [1,4,0,7,9,2,0,8,6,0,3] [] [] t50795 = true := by
  dsimp only [t50795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86675_ok,t86676_ok,t86677_ok,t86678_ok]
  decide +kernel
def t50794 : CertTree := (.conflictDup 0 3 7 9)
theorem t50794_ok : checkTreeNode 12 85 10 [1,4,9,7,0,2,0,8,6,0,3] [] [] t50794 = true := by
  decide +kernel
def t50793 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t50793_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,0,8,6,0,3] [9] [] t50793 = true := by
  decide +kernel
def t50792 : CertTree := (.advance 5 7 t86674)
theorem t50792_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,8,0,6,9,3] [] [] t50792 = true := by
  dsimp only [t50792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86674_ok]
  decide +kernel
def t50791 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50791_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,8,9,6,0,3] [] [] t50791 = true := by
  decide +kernel
def t50790 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2),(1111,p 0x5294)] [])
theorem t50790_ok : checkTreeNode 12 85 10 [1,4,0,7,9,2,8,0,6,0,3] [] [] t50790 = true := by
  decide +kernel
def t50789 : CertTree := (.dual 10001 [(1667,p 0x172d4926420e21061e3148),(833,p 0x5cb5249908388418314a)] [])
theorem t50789_ok : checkTreeNode 12 85 10 [1,4,9,7,0,2,8,0,6,0,3] [] [] t50789 = true := by
  decide +kernel
def t50788 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t50788_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,8,0,6,0,3] [9] [] t50788 = true := by
  decide +kernel
def t50787 : CertTree := (.conflictDup 3 5 8 10)
theorem t50787_ok : checkTreeNode 12 85 10 [1,4,0,7,8,2,0,0,6,9,3] [] [] t50787 = true := by
  decide +kernel
def t50786 : CertTree := (.conflictDup 3 5 7 9)
theorem t50786_ok : checkTreeNode 12 85 10 [1,4,0,7,8,2,0,9,6,0,3] [] [] t50786 = true := by
  decide +kernel
def t50785 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2),(1111,p 0x5294)] [])
theorem t50785_ok : checkTreeNode 12 85 10 [1,4,0,7,8,2,9,0,6,0,3] [] [] t50785 = true := by
  decide +kernel
def t50784 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t50784_ok : checkTreeNode 12 85 10 [1,4,9,7,8,2,0,0,6,0,3] [] [] t50784 = true := by
  decide +kernel
def t50783 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t50783_ok : checkTreeNode 12 85 10 [1,4,0,7,8,2,0,0,6,0,3] [9] [] t50783 = true := by
  decide +kernel
def t50782 : CertTree := (.conflictDup 0 3 9 11)
theorem t50782_ok : checkTreeNode 12 85 10 [1,4,7,0,0,2,0,8,6,9,3] [] [] t50782 = true := by
  decide +kernel
def t50781 : CertTree := (.conflictDup 1 3 5 7)
theorem t50781_ok : checkTreeNode 12 85 10 [1,4,7,0,0,2,9,8,6,0,3] [] [] t50781 = true := by
  decide +kernel
def t50780 : CertTree := (.conflictDup 1 3 4 6)
theorem t50780_ok : checkTreeNode 12 85 10 [1,4,7,0,9,2,0,8,6,0,3] [] [] t50780 = true := by
  decide +kernel
def t50779 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t50779_ok : checkTreeNode 12 85 10 [1,4,7,9,0,2,0,8,6,0,3] [] [] t50779 = true := by
  decide +kernel
def t50778 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t50778_ok : checkTreeNode 12 85 10 [1,4,7,0,0,2,0,8,6,0,3] [9] [] t50778 = true := by
  decide +kernel
def t50777 : CertTree := (.conflictDup 0 3 9 11)
theorem t50777_ok : checkTreeNode 12 85 10 [1,4,7,0,0,2,8,0,6,9,3] [] [] t50777 = true := by
  decide +kernel
def t50776 : CertTree := (.dual 10002 [(1429,p 0x2e5a9229481e68841842082102),(1428,p 0x2d4a1a2108)] [])
theorem t50776_ok : checkTreeNode 12 85 10 [1,4,7,0,0,2,8,9,6,0,3] [] [] t50776 = true := by
  decide +kernel
def t50775 : CertTree := (.conflictDup 1 3 4 6)
theorem t50775_ok : checkTreeNode 12 85 10 [1,4,7,0,9,2,8,0,6,0,3] [] [] t50775 = true := by
  decide +kernel
def t50774 : CertTree := (.dual 10001 [(1667,p 0x172d4926420e21061e3148),(833,p 0x5cb5249908388418314a)] [])
theorem t50774_ok : checkTreeNode 12 85 10 [1,4,7,9,0,2,8,0,6,0,3] [] [] t50774 = true := by
  decide +kernel
def t50773 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t50773_ok : checkTreeNode 12 85 10 [1,4,7,0,0,2,8,0,6,0,3] [9] [] t50773 = true := by
  decide +kernel
def t26525 : CertTree := (.branch false t50830 [(2,t50831),(3,t50832),(4,t50833),(6,t50834)])
theorem t26525_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,8,6,7,3] [] [] t26525 = true := by
  dsimp only [t26525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50830_ok,t50831_ok,t50832_ok,t50833_ok,t50834_ok]
  decide +kernel
def t26524 : CertTree := (.conflictDup 5 7 9 11)
theorem t26524_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,8,0,6,7,3] [] [] t26524 = true := by
  decide +kernel
def t26523 : CertTree := (.conflictDup 4 6 9 11)
theorem t26523_ok : checkTreeNode 12 85 9 [1,4,0,0,8,2,0,0,6,7,3] [] [] t26523 = true := by
  decide +kernel
def t26522 : CertTree := (.branch false t50825 [(2,t50826),(4,t50827),(6,t50828),(7,t50829)])
theorem t26522_ok : checkTreeNode 12 85 9 [1,4,0,8,0,2,0,0,6,7,3] [] [] t26522 = true := by
  dsimp only [t26522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50825_ok,t50826_ok,t50827_ok,t50828_ok,t50829_ok]
  decide +kernel
def t26521 : CertTree := (.conflictDup 0 3 8 10)
theorem t26521_ok : checkTreeNode 12 85 9 [1,4,8,0,0,2,0,0,6,7,3] [] [] t26521 = true := by
  decide +kernel
def t26520 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t26520_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,0,6,7,3] [8] [] t26520 = true := by
  decide +kernel
def t26519 : CertTree := (.branch false t50820 [(2,t50821),(3,t50822),(4,t50823),(6,t50824)])
theorem t26519_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,7,6,8,3] [] [] t26519 = true := by
  dsimp only [t26519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50820_ok,t50821_ok,t50822_ok,t50823_ok,t50824_ok]
  decide +kernel
def t26518 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t26518_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,8,7,6,0,3] [] [] t26518 = true := by
  decide +kernel
def t26517 : CertTree := (.branch false t50815 [(2,t50816),(3,t50817),(6,t50818),(9,t50819)])
theorem t26517_ok : checkTreeNode 12 85 9 [1,4,0,0,8,2,0,7,6,0,3] [] [] t26517 = true := by
  dsimp only [t26517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50815_ok,t50816_ok,t50817_ok,t50818_ok,t50819_ok]
  decide +kernel
def t26516 : CertTree := (.branch false t50810 [(2,t50811),(4,t50812),(6,t50813),(9,t50814)])
theorem t26516_ok : checkTreeNode 12 85 9 [1,4,0,8,0,2,0,7,6,0,3] [] [] t26516 = true := by
  dsimp only [t26516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50810_ok,t50811_ok,t50812_ok,t50813_ok,t50814_ok]
  decide +kernel
def t26515 : CertTree := (.conflictDup 0 3 7 9)
theorem t26515_ok : checkTreeNode 12 85 9 [1,4,8,0,0,2,0,7,6,0,3] [] [] t26515 = true := by
  decide +kernel
def t26514 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t26514_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,7,6,0,3] [8] [] t26514 = true := by
  decide +kernel
def t26513 : CertTree := (.advance 5 7 t50809)
theorem t26513_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,7,0,6,8,3] [] [] t26513 = true := by
  dsimp only [t26513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50809_ok]
  decide +kernel
def t26512 : CertTree := (.dual 10001 [(127,p 0x172d4916a40b51c5a8c5533c718838c2),(126,p 0x172d4916a40b51c5a8c4cf34618830c2),(253,p 0x5cb5245a903cd2c418820c2),(633,p 0x5cb5245a903cd24418820c2),(507,p 0x172d491a48e18c4)] [])
theorem t26512_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,7,8,6,0,3] [] [] t26512 = true := by
  decide +kernel
def t26511 : CertTree := (.advance 5 7 t50808)
theorem t26511_ok : checkTreeNode 12 85 9 [1,4,0,0,8,2,7,0,6,0,3] [] [] t26511 = true := by
  dsimp only [t26511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50808_ok]
  decide +kernel
def t26510 : CertTree := (.advance 5 7 t50807)
theorem t26510_ok : checkTreeNode 12 85 9 [1,4,0,8,0,2,7,0,6,0,3] [] [] t26510 = true := by
  dsimp only [t26510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50807_ok]
  decide +kernel
def t26509 : CertTree := (.advance 5 7 t50806)
theorem t26509_ok : checkTreeNode 12 85 9 [1,4,8,0,0,2,7,0,6,0,3] [] [] t26509 = true := by
  dsimp only [t26509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50806_ok]
  decide +kernel
def t26508 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t26508_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,7,0,6,0,3] [8] [] t26508 = true := by
  decide +kernel
def t26507 : CertTree := (.advance 4 6 t50805)
theorem t26507_ok : checkTreeNode 12 85 9 [1,4,0,0,7,2,0,0,6,8,3] [] [] t26507 = true := by
  dsimp only [t26507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50805_ok]
  decide +kernel
def t26506 : CertTree := (.advance 4 6 t50804)
theorem t26506_ok : checkTreeNode 12 85 9 [1,4,0,0,7,2,0,8,6,0,3] [] [] t26506 = true := by
  dsimp only [t26506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50804_ok]
  decide +kernel
def t26505 : CertTree := (.dual 33 [(1,p 0x172d492e5a0e2d061282913c718838c2),(2,p 0xb96a493210710830d1c318818c2),(3,p 0x5cb524990838d1c318818c2),(1,p 0x1729491084091c318818c2)] [])
theorem t26505_ok : checkTreeNode 12 85 9 [1,4,0,0,7,2,8,0,6,0,3] [] [] t26505 = true := by
  decide +kernel
def t26504 : CertTree := (.advance 4 6 t50803)
theorem t26504_ok : checkTreeNode 12 85 9 [1,4,0,8,7,2,0,0,6,0,3] [] [] t26504 = true := by
  dsimp only [t26504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50803_ok]
  decide +kernel
def t26503 : CertTree := (.dual 33 [(1,p 0x172d492e992730939478c41862083102),(1,p 0x172d492e992730839478c41862083102),(7,p 0xb94a4933c73982108)] [])
theorem t26503_ok : checkTreeNode 12 85 9 [1,4,8,0,7,2,0,0,6,0,3] [] [] t26503 = true := by
  decide +kernel
def t26502 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t26502_ok : checkTreeNode 12 85 9 [1,4,0,0,7,2,0,0,6,0,3] [8] [] t26502 = true := by
  decide +kernel
def t26501 : CertTree := (.branch false t50798 [(2,t50799),(4,t50800),(6,t50801),(7,t50802)])
theorem t26501_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,0,0,6,8,3] [] [] t26501 = true := by
  dsimp only [t26501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50798_ok,t50799_ok,t50800_ok,t50801_ok,t50802_ok]
  decide +kernel
def t26500 : CertTree := (.branch false t50793 [(2,t50794),(4,t50795),(6,t50796),(9,t50797)])
theorem t26500_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,0,8,6,0,3] [] [] t26500 = true := by
  dsimp only [t26500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50793_ok,t50794_ok,t50795_ok,t50796_ok,t50797_ok]
  decide +kernel
def t26499 : CertTree := (.branch false t50788 [(2,t50789),(4,t50790),(7,t50791),(9,t50792)])
theorem t26499_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,8,0,6,0,3] [] [] t26499 = true := by
  dsimp only [t26499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50788_ok,t50789_ok,t50790_ok,t50791_ok,t50792_ok]
  decide +kernel
def t26498 : CertTree := (.branch false t50783 [(2,t50784),(6,t50785),(7,t50786),(9,t50787)])
theorem t26498_ok : checkTreeNode 12 85 9 [1,4,0,7,8,2,0,0,6,0,3] [] [] t26498 = true := by
  dsimp only [t26498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50783_ok,t50784_ok,t50785_ok,t50786_ok,t50787_ok]
  decide +kernel
def t26497 : CertTree := (.dual 9 [(1,p 0x5cb524aa649cc3c62902946),(1,p 0x2e5a924cf1ce61a2948)] [])
theorem t26497_ok : checkTreeNode 12 85 9 [1,4,8,7,0,2,0,0,6,0,3] [] [] t26497 = true := by
  decide +kernel
def t26496 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t26496_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,0,0,6,0,3] [8] [] t26496 = true := by
  decide +kernel
def t26495 : CertTree := (.conflictDup 1 3 9 11)
theorem t26495_ok : checkTreeNode 12 85 9 [1,4,7,0,0,2,0,0,6,8,3] [] [] t26495 = true := by
  decide +kernel
def t26494 : CertTree := (.branch false t50778 [(3,t50779),(4,t50780),(6,t50781),(9,t50782)])
theorem t26494_ok : checkTreeNode 12 85 9 [1,4,7,0,0,2,0,8,6,0,3] [] [] t26494 = true := by
  dsimp only [t26494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50778_ok,t50779_ok,t50780_ok,t50781_ok,t50782_ok]
  decide +kernel
def t26493 : CertTree := (.branch false t50773 [(3,t50774),(4,t50775),(7,t50776),(9,t50777)])
theorem t26493_ok : checkTreeNode 12 85 9 [1,4,7,0,0,2,8,0,6,0,3] [] [] t26493 = true := by
  dsimp only [t26493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50773_ok,t50774_ok,t50775_ok,t50776_ok,t50777_ok]
  decide +kernel
def t26492 : CertTree := (.dual 9999 [(128,p 0x172d492eb94730939478e41862083102),(513,p 0x172d492e992730839468c41862083102),(1667,p 0xb94a4933c73982108),(384,p 0x16a5113c73982108)] [])
theorem t26492_ok : checkTreeNode 12 85 9 [1,4,7,0,8,2,0,0,6,0,3] [] [] t26492 = true := by
  decide +kernel
def t26491 : CertTree := (.dual 9 [(1,p 0x5cb524aa649cc3c62902946),(1,p 0x2e5a924cf1ce61a2948)] [])
theorem t26491_ok : checkTreeNode 12 85 9 [1,4,7,8,0,2,0,0,6,0,3] [] [] t26491 = true := by
  decide +kernel
def t26490 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t26490_ok : checkTreeNode 12 85 9 [1,4,7,0,0,2,0,0,6,0,3] [8] [] t26490 = true := by
  decide +kernel
def t13128 : CertTree := (.branch false t26520 [(2,t26521),(3,t26522),(4,t26523),(6,t26524),(7,t26525)])
theorem t13128_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,0,6,7,3] [] [] t13128 = true := by
  dsimp only [t13128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26520_ok,t26521_ok,t26522_ok,t26523_ok,t26524_ok,t26525_ok]
  decide +kernel
def t13127 : CertTree := (.branch false t26514 [(2,t26515),(3,t26516),(4,t26517),(6,t26518),(9,t26519)])
theorem t13127_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,7,6,0,3] [] [] t13127 = true := by
  dsimp only [t13127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26514_ok,t26515_ok,t26516_ok,t26517_ok,t26518_ok,t26519_ok]
  decide +kernel
def t13126 : CertTree := (.branch false t26508 [(2,t26509),(3,t26510),(4,t26511),(7,t26512),(9,t26513)])
theorem t13126_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,7,0,6,0,3] [] [] t13126 = true := by
  dsimp only [t13126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26508_ok,t26509_ok,t26510_ok,t26511_ok,t26512_ok,t26513_ok]
  decide +kernel
def t13125 : CertTree := (.branch false t26502 [(2,t26503),(3,t26504),(6,t26505),(7,t26506),(9,t26507)])
theorem t13125_ok : checkTreeNode 12 85 8 [1,4,0,0,7,2,0,0,6,0,3] [] [] t13125 = true := by
  dsimp only [t13125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26502_ok,t26503_ok,t26504_ok,t26505_ok,t26506_ok,t26507_ok]
  decide +kernel
def t13124 : CertTree := (.branch false t26496 [(2,t26497),(4,t26498),(6,t26499),(7,t26500),(9,t26501)])
theorem t13124_ok : checkTreeNode 12 85 8 [1,4,0,7,0,2,0,0,6,0,3] [] [] t13124 = true := by
  dsimp only [t13124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26496_ok,t26497_ok,t26498_ok,t26499_ok,t26500_ok,t26501_ok]
  decide +kernel
def t13123 : CertTree := (.branch false t26490 [(3,t26491),(4,t26492),(6,t26493),(7,t26494),(9,t26495)])
theorem t13123_ok : checkTreeNode 12 85 8 [1,4,7,0,0,2,0,0,6,0,3] [] [] t13123 = true := by
  dsimp only [t13123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26490_ok,t26491_ok,t26492_ok,t26493_ok,t26494_ok,t26495_ok]
  decide +kernel
def t13122 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t13122_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,0,6,0,3] [7] [] t13122 = true := by
  decide +kernel
def t5781 : CertTree := (.branch false t13122 [(2,t13123),(3,t13124),(4,t13125),(6,t13126),(7,t13127),(9,t13128)])
theorem t5781_ok : checkTreeNode 12 85 7 [1,4,0,0,0,2,0,0,6,0,3] [] [] t5781 = true := by
  dsimp only [t5781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13122_ok,t13123_ok,t13124_ok,t13125_ok,t13126_ok,t13127_ok,t13128_ok]
  decide +kernel
end Pure12L85
