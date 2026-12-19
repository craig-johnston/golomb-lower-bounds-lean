import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t117825 : CertTree := (.conflictDup 4 7 7 9)
theorem t117825_ok : checkTreeNode 12 85 12 [1,2,0,0,10,4,5,11,8,7,6] [] [] t117825 = true := by
  decide +kernel
def t117824 : CertTree := (.conflictDup 3 5 8 11)
theorem t117824_ok : checkTreeNode 12 85 12 [1,2,0,11,10,4,5,0,8,7,6] [] [] t117824 = true := by
  decide +kernel
def t117823 : CertTree := (.conflictDup 1 3 9 11)
theorem t117823_ok : checkTreeNode 12 85 12 [1,2,11,0,10,4,5,0,8,7,6] [] [] t117823 = true := by
  decide +kernel
def t117822 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t117822_ok : checkTreeNode 12 85 12 [1,2,0,0,10,4,5,0,8,7,6] [11] [] t117822 = true := by
  decide +kernel
def t117821 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t117821_ok : checkTreeNode 12 85 12 [1,2,0,10,0,4,5,11,8,7,6] [] [] t117821 = true := by
  decide +kernel
def t117820 : CertTree := (.conflictDup 3 5 8 11)
theorem t117820_ok : checkTreeNode 12 85 12 [1,2,0,10,11,4,5,0,8,7,6] [] [] t117820 = true := by
  decide +kernel
def t117819 : CertTree := (.conflictDup 1 3 9 11)
theorem t117819_ok : checkTreeNode 12 85 12 [1,2,11,10,0,4,5,0,8,7,6] [] [] t117819 = true := by
  decide +kernel
def t117818 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t117818_ok : checkTreeNode 12 85 12 [1,2,0,10,0,4,5,0,8,7,6] [11] [] t117818 = true := by
  decide +kernel
def t117817 : CertTree := (.conflictDup 6 8 8 11)
theorem t117817_ok : checkTreeNode 12 85 12 [1,2,0,0,5,4,11,10,8,7,6] [] [] t117817 = true := by
  decide +kernel
def t117816 : CertTree := (.dual 9997 [(500,p 0xb94730939441c834618830c2),(333,p 0x992730839439c834618830c2)] [])
theorem t117816_ok : checkTreeNode 12 85 12 [1,2,0,11,5,4,0,10,8,7,6] [] [] t117816 = true := by
  decide +kernel
def t117815 : CertTree := (.conflictDup 1 3 9 11)
theorem t117815_ok : checkTreeNode 12 85 12 [1,2,11,0,5,4,0,10,8,7,6] [] [] t117815 = true := by
  decide +kernel
def t117814 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117814_ok : checkTreeNode 12 85 12 [1,2,0,0,5,4,0,10,8,7,6] [11] [] t117814 = true := by
  decide +kernel
def t117813 : CertTree := (.conflictDup 5 8 8 11)
theorem t117813_ok : checkTreeNode 12 85 12 [1,2,0,0,5,4,11,8,10,7,6] [] [] t117813 = true := by
  decide +kernel
def t117812 : CertTree := (.dual 9996 [(333,p 0xb96730939441c834618830c2),(500,p 0x992730839441c834618830c2)] [])
theorem t117812_ok : checkTreeNode 12 85 12 [1,2,0,11,5,4,0,8,10,7,6] [] [] t117812 = true := by
  decide +kernel
def t117811 : CertTree := (.conflictDup 1 3 9 11)
theorem t117811_ok : checkTreeNode 12 85 12 [1,2,11,0,5,4,0,8,10,7,6] [] [] t117811 = true := by
  decide +kernel
def t117810 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117810_ok : checkTreeNode 12 85 12 [1,2,0,0,5,4,0,8,10,7,6] [11] [] t117810 = true := by
  decide +kernel
def t79512 : CertTree := (.conflictDup 4 7 8 11)
theorem t79512_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,10,5,9,7,6] [] [] t79512 = true := by
  decide +kernel
def t79511 : CertTree := (.conflictDup 3 6 8 11)
theorem t79511_ok : checkTreeNode 12 85 11 [1,2,0,10,8,4,0,5,9,7,6] [] [] t79511 = true := by
  decide +kernel
def t79510 : CertTree := (.conflictDup 0 3 9 11)
theorem t79510_ok : checkTreeNode 12 85 11 [1,2,10,0,8,4,0,5,9,7,6] [] [] t79510 = true := by
  decide +kernel
def t79509 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79509_ok : checkTreeNode 12 85 11 [1,2,0,0,8,4,0,5,9,7,6] [10] [] t79509 = true := by
  decide +kernel
def t79508 : CertTree := (.conflictDup 6 8 8 10)
theorem t79508_ok : checkTreeNode 12 85 11 [1,2,0,0,0,4,5,10,8,7,6] [] [] t79508 = true := by
  decide +kernel
def t79507 : CertTree := (.branch false t117822 [(2,t117823),(3,t117824),(7,t117825)])
theorem t79507_ok : checkTreeNode 12 85 11 [1,2,0,0,10,4,5,0,8,7,6] [] [] t79507 = true := by
  dsimp only [t79507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117822_ok,t117823_ok,t117824_ok,t117825_ok]
  decide +kernel
def t79506 : CertTree := (.branch false t117818 [(2,t117819),(4,t117820),(7,t117821)])
theorem t79506_ok : checkTreeNode 12 85 11 [1,2,0,10,0,4,5,0,8,7,6] [] [] t79506 = true := by
  dsimp only [t79506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117818_ok,t117819_ok,t117820_ok,t117821_ok]
  decide +kernel
def t79505 : CertTree := (.conflictDup 0 3 9 11)
theorem t79505_ok : checkTreeNode 12 85 11 [1,2,10,0,0,4,5,0,8,7,6] [] [] t79505 = true := by
  decide +kernel
def t79504 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t79504_ok : checkTreeNode 12 85 11 [1,2,0,0,0,4,5,0,8,7,6] [10] [] t79504 = true := by
  decide +kernel
def t79503 : CertTree := (.conflictDup 6 8 8 10)
theorem t79503_ok : checkTreeNode 12 85 11 [1,2,0,0,0,4,5,10,7,8,6] [] [] t79503 = true := by
  decide +kernel
def t79502 : CertTree := (.conflictDup 4 6 9 11)
theorem t79502_ok : checkTreeNode 12 85 11 [1,2,0,0,10,4,5,0,7,8,6] [] [] t79502 = true := by
  decide +kernel
def t79501 : CertTree := (.dual 33 [(1,p 0x2e5a0e2d062641483c718838c2),(2,p 0x2a4a0e25061e314824418820c2),(1,p 0x26420e21061e314824418820c2)] [])
theorem t79501_ok : checkTreeNode 12 85 11 [1,2,0,10,0,4,5,0,7,8,6] [] [] t79501 = true := by
  decide +kernel
def t79500 : CertTree := (.dual 2 [(1,p 0x21081a2108),(1,p 0x84202108)] [])
theorem t79500_ok : checkTreeNode 12 85 11 [1,2,10,0,0,4,5,0,7,8,6] [] [] t79500 = true := by
  decide +kernel
def t79499 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t79499_ok : checkTreeNode 12 85 11 [1,2,0,0,0,4,5,0,7,8,6] [10] [] t79499 = true := by
  decide +kernel
def t79498 : CertTree := (.branch false t117814 [(2,t117815),(3,t117816),(6,t117817)])
theorem t79498_ok : checkTreeNode 12 85 11 [1,2,0,0,5,4,0,10,8,7,6] [] [] t79498 = true := by
  dsimp only [t79498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117814_ok,t117815_ok,t117816_ok,t117817_ok]
  decide +kernel
def t79497 : CertTree := (.dual 10002 [(417,p 0x2e5a0e250612828f34618828c2),(1666,p 0x990838d1c318818c2)] [])
theorem t79497_ok : checkTreeNode 12 85 11 [1,2,0,0,5,4,10,0,8,7,6] [] [] t79497 = true := by
  decide +kernel
def t79496 : CertTree := (.conflictDup 3 5 8 10)
theorem t79496_ok : checkTreeNode 12 85 11 [1,2,0,10,5,4,0,0,8,7,6] [] [] t79496 = true := by
  decide +kernel
def t79495 : CertTree := (.conflictDup 0 3 9 11)
theorem t79495_ok : checkTreeNode 12 85 11 [1,2,10,0,5,4,0,0,8,7,6] [] [] t79495 = true := by
  decide +kernel
def t79494 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t79494_ok : checkTreeNode 12 85 11 [1,2,0,0,5,4,0,0,8,7,6] [10] [] t79494 = true := by
  decide +kernel
def t79493 : CertTree := (.branch false t117810 [(2,t117811),(3,t117812),(6,t117813)])
theorem t79493_ok : checkTreeNode 12 85 11 [1,2,0,0,5,4,0,8,10,7,6] [] [] t79493 = true := by
  dsimp only [t79493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117810_ok,t117811_ok,t117812_ok,t117813_ok]
  decide +kernel
def t79492 : CertTree := (.dual 9996 [(370,p 0x5cb4a05a4e252612929134618830c2),(1111,p 0xb92940d1c318818c2),(741,p 0x14948b1c318818c2)] [])
theorem t79492_ok : checkTreeNode 12 85 11 [1,2,0,0,5,4,10,8,0,7,6] [] [] t79492 = true := by
  decide +kernel
def t79491 : CertTree := (.dual 9997 [(833,p 0x5cb4a0992730939441c834618830c2),(2500,p 0x4a52)] [])
theorem t79491_ok : checkTreeNode 12 85 11 [1,2,0,10,5,4,0,8,0,7,6] [] [] t79491 = true := by
  decide +kernel
def t79490 : CertTree := (.conflictDup 0 3 9 11)
theorem t79490_ok : checkTreeNode 12 85 11 [1,2,10,0,5,4,0,8,0,7,6] [] [] t79490 = true := by
  decide +kernel
def t79489 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79489_ok : checkTreeNode 12 85 11 [1,2,0,0,5,4,0,8,0,7,6] [10] [] t79489 = true := by
  decide +kernel
def t79488 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t79488_ok : checkTreeNode 12 85 11 [1,2,0,5,0,4,10,9,8,7,6] [] [] t79488 = true := by
  decide +kernel
def t79487 : CertTree := (.conflictDup 3 5 8 10)
theorem t79487_ok : checkTreeNode 12 85 11 [1,2,0,5,10,4,0,9,8,7,6] [] [] t79487 = true := by
  decide +kernel
def t79486 : CertTree := (.conflictDup 0 3 9 11)
theorem t79486_ok : checkTreeNode 12 85 11 [1,2,10,5,0,4,0,9,8,7,6] [] [] t79486 = true := by
  decide +kernel
def t79485 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79485_ok : checkTreeNode 12 85 11 [1,2,0,5,0,4,0,9,8,7,6] [10] [] t79485 = true := by
  decide +kernel
def t43599 : CertTree := (.branch false t79509 [(2,t79510),(3,t79511),(6,t79512)])
theorem t43599_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,0,5,9,7,6] [] [] t43599 = true := by
  dsimp only [t43599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79509_ok,t79510_ok,t79511_ok,t79512_ok]
  decide +kernel
def t43598 : CertTree := (.conflictDup 5 7 9 11)
theorem t43598_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,9,5,0,7,6] [] [] t43598 = true := by
  decide +kernel
def t43597 : CertTree := (.dual 10000 [(556,p 0x5cb4a0b94730939441c834618830c2),(277,p 0x5cb4a0990730839439c834618830c2),(1389,p 0x4a52)] [])
theorem t43597_ok : checkTreeNode 12 85 10 [1,2,0,9,8,4,0,5,0,7,6] [] [] t43597 = true := by
  decide +kernel
def t43596 : CertTree := (.conflictDup 0 3 4 6)
theorem t43596_ok : checkTreeNode 12 85 10 [1,2,9,0,8,4,0,5,0,7,6] [] [] t43596 = true := by
  decide +kernel
def t43595 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t43595_ok : checkTreeNode 12 85 10 [1,2,0,0,8,4,0,5,0,7,6] [9] [] t43595 = true := by
  decide +kernel
def t43594 : CertTree := (.branch false t79504 [(2,t79505),(3,t79506),(4,t79507),(7,t79508)])
theorem t43594_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,5,0,8,7,6] [] [] t43594 = true := by
  dsimp only [t43594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79504_ok,t79505_ok,t79506_ok,t79507_ok,t79508_ok]
  decide +kernel
def t43593 : CertTree := (.branch false t79499 [(2,t79500),(3,t79501),(4,t79502),(7,t79503)])
theorem t43593_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,5,0,7,8,6] [] [] t43593 = true := by
  dsimp only [t43593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79499_ok,t79500_ok,t79501_ok,t79502_ok,t79503_ok]
  decide +kernel
def t43592 : CertTree := (.branch false t79494 [(2,t79495),(3,t79496),(6,t79497),(7,t79498)])
theorem t43592_ok : checkTreeNode 12 85 10 [1,2,0,0,5,4,0,0,8,7,6] [] [] t43592 = true := by
  dsimp only [t43592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79494_ok,t79495_ok,t79496_ok,t79497_ok,t79498_ok]
  decide +kernel
def t43591 : CertTree := (.branch false t79489 [(2,t79490),(3,t79491),(6,t79492),(8,t79493)])
theorem t43591_ok : checkTreeNode 12 85 10 [1,2,0,0,5,4,0,8,0,7,6] [] [] t43591 = true := by
  dsimp only [t43591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79489_ok,t79490_ok,t79491_ok,t79492_ok,t79493_ok]
  decide +kernel
def t43590 : CertTree := (.branch false t79485 [(2,t79486),(4,t79487),(6,t79488)])
theorem t43590_ok : checkTreeNode 12 85 10 [1,2,0,5,0,4,0,9,8,7,6] [] [] t43590 = true := by
  dsimp only [t43590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79485_ok,t79486_ok,t79487_ok,t79488_ok]
  decide +kernel
def t43589 : CertTree := (.conflictDup 5 7 9 11)
theorem t43589_ok : checkTreeNode 12 85 10 [1,2,0,5,0,4,9,0,8,7,6] [] [] t43589 = true := by
  decide +kernel
def t43588 : CertTree := (.conflictDup 4 6 9 11)
theorem t43588_ok : checkTreeNode 12 85 10 [1,2,0,5,9,4,0,0,8,7,6] [] [] t43588 = true := by
  decide +kernel
def t43587 : CertTree := (.dual 48 [(2,p 0x2eb9273111ca40c51852882942),(1,p 0xba641cc3c62902946),(2,p 0x5d120e61e3148),(3,p 0x4511ce61a2948),(1,p 0x44739c294a)] [])
theorem t43587_ok : checkTreeNode 12 85 10 [1,2,9,5,0,4,0,0,8,7,6] [] [] t43587 = true := by
  decide +kernel
def t43586 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43586_ok : checkTreeNode 12 85 10 [1,2,0,5,0,4,0,0,8,7,6] [9] [] t43586 = true := by
  decide +kernel
def t21980 : CertTree := (.conflictDup 7 9 9 11)
theorem t21980_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,5,8,7,6] [] [] t21980 = true := by
  decide +kernel
def t21979 : CertTree := (.conflictDup 6 8 9 11)
theorem t21979_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,8,5,0,7,6] [] [] t21979 = true := by
  decide +kernel
def t21978 : CertTree := (.branch false t43595 [(2,t43596),(3,t43597),(6,t43598),(8,t43599)])
theorem t21978_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,0,5,0,7,6] [] [] t21978 = true := by
  dsimp only [t21978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43595_ok,t43596_ok,t43597_ok,t43598_ok,t43599_ok]
  decide +kernel
def t21977 : CertTree := (.dual 10003 [(417,p 0xb96941728e622414834618830c2),(416,p 0xb96941320e61e314824418820c2),(417,p 0xb96941120e61e314824418820c2)] [])
theorem t21977_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,0,5,0,7,6] [] [] t21977 = true := by
  decide +kernel
def t21976 : CertTree := (.dual 10002 [(1429,p 0xb94941120e61e68841842082102),(714,p 0xa9294111ce61a2108),(714,p 0x4a521ce71a2108)] [])
theorem t21976_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,0,5,0,7,6] [] [] t21976 = true := by
  decide +kernel
def t21975 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t21975_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,5,0,7,6] [8] [] t21975 = true := by
  decide +kernel
def t21974 : CertTree := (.advance 5 7 t43594)
theorem t21974_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,5,0,8,7,6] [] [] t21974 = true := by
  dsimp only [t21974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43594_ok]
  decide +kernel
def t21973 : CertTree := (.conflictDup 6 8 9 11)
theorem t21973_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,5,8,0,7,6] [] [] t21973 = true := by
  decide +kernel
def t21972 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d061482933c718838c2),(1250,p 0x2e890838b1c318818c2)] [])
theorem t21972_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,5,0,0,7,6] [] [] t21972 = true := by
  decide +kernel
def t21971 : CertTree := (.dual 6 [(1,p 0xbaa4a0e21061e394824418820c2)] [])
theorem t21971_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,5,0,0,7,6] [] [] t21971 = true := by
  decide +kernel
def t21970 : CertTree := (.dual 20 [(1,p 0x5d321071e58a41842082102),(4,p 0x1744841c6922106),(2,p 0x1544841c5922106),(2,p 0x2108162108),(3,p 0x8420294a)] [])
theorem t21970_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,5,0,0,7,6] [] [] t21970 = true := by
  decide +kernel
def t21969 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t21969_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,5,0,0,7,6] [8] [] t21969 = true := by
  decide +kernel
def t21968 : CertTree := (.advance 5 7 t43593)
theorem t21968_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,5,0,7,8,6] [] [] t21968 = true := by
  dsimp only [t21968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43593_ok]
  decide +kernel
def t21967 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t21967_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,5,8,7,0,6] [] [] t21967 = true := by
  decide +kernel
def t21966 : CertTree := (.dual 10003 [(208,p 0x172d492e5a0e290612828f34618830c2),(209,p 0x172d492e520e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t21966_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,5,0,7,0,6] [] [] t21966 = true := by
  decide +kernel
def t21965 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t21965_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,5,0,7,0,6] [] [] t21965 = true := by
  decide +kernel
def t21964 : CertTree := (.dual 9997 [(408,p 0x172d492e5a0e2d062678e41872083102),(408,p 0x172d492e4a0e25061e68841842082102),(204,p 0x172d4926420e21061e68841842082102),(204,p 0x2e5a9221081a2108),(1837,p 0x5294)] [])
theorem t21964_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,5,0,7,0,6] [] [] t21964 = true := by
  decide +kernel
def t21963 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t21963_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,5,0,7,0,6] [8] [] t21963 = true := by
  decide +kernel
def t21962 : CertTree := (.advance 4 6 t43592)
theorem t21962_ok : checkTreeNode 12 85 9 [1,2,0,0,5,4,0,0,8,7,6] [] [] t21962 = true := by
  dsimp only [t21962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43592_ok]
  decide +kernel
def t21961 : CertTree := (.advance 4 6 t43591)
theorem t21961_ok : checkTreeNode 12 85 9 [1,2,0,0,5,4,0,8,0,7,6] [] [] t21961 = true := by
  dsimp only [t21961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43591_ok]
  decide +kernel
def t21960 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d061482933c718838c2),(1250,p 0x2e890838b1c318818c2)] [])
theorem t21960_ok : checkTreeNode 12 85 9 [1,2,0,0,5,4,8,0,0,7,6] [] [] t21960 = true := by
  decide +kernel
def t21959 : CertTree := (.conflictDup 3 5 9 11)
theorem t21959_ok : checkTreeNode 12 85 9 [1,2,0,8,5,4,0,0,0,7,6] [] [] t21959 = true := by
  decide +kernel
def t21958 : CertTree := (.dual 40 [(1,p 0xbaeb96730a39478e41862083102),(1,p 0xbae992730839478e41862083102),(1,p 0xbae992730839468c41862083102),(3,p 0x2a89e39cc),(4,p 0x264210)] [])
theorem t21958_ok : checkTreeNode 12 85 9 [1,2,8,0,5,4,0,0,0,7,6] [] [] t21958 = true := by
  decide +kernel
def t21957 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t21957_ok : checkTreeNode 12 85 9 [1,2,0,0,5,4,0,0,0,7,6] [8] [] t21957 = true := by
  decide +kernel
def t21956 : CertTree := (.branch false t43586 [(2,t43587),(4,t43588),(6,t43589),(7,t43590)])
theorem t21956_ok : checkTreeNode 12 85 9 [1,2,0,5,0,4,0,0,8,7,6] [] [] t21956 = true := by
  dsimp only [t21956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43586_ok,t43587_ok,t43588_ok,t43589_ok,t43590_ok]
  decide +kernel
def t21955 : CertTree := (.dual 10003 [(417,p 0xb96941728e622414834618830c2),(416,p 0xb96941320e61e314824418820c2),(417,p 0xb96941120e61e314824418820c2)] [])
theorem t21955_ok : checkTreeNode 12 85 9 [1,2,0,5,0,4,0,8,0,7,6] [] [] t21955 = true := by
  decide +kernel
def t21954 : CertTree := (.dual 6 [(1,p 0xbaa4a0e21061e394824418820c2)] [])
theorem t21954_ok : checkTreeNode 12 85 9 [1,2,0,5,0,4,8,0,0,7,6] [] [] t21954 = true := by
  decide +kernel
def t21953 : CertTree := (.conflictDup 3 5 9 11)
theorem t21953_ok : checkTreeNode 12 85 9 [1,2,0,5,8,4,0,0,0,7,6] [] [] t21953 = true := by
  decide +kernel
def t21952 : CertTree := (.conflictDup 2 4 9 11)
theorem t21952_ok : checkTreeNode 12 85 9 [1,2,8,5,0,4,0,0,0,7,6] [] [] t21952 = true := by
  decide +kernel
def t21951 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t21951_ok : checkTreeNode 12 85 9 [1,2,0,5,0,4,0,0,0,7,6] [8] [] t21951 = true := by
  decide +kernel
def t10629 : CertTree := (.branch false t21975 [(2,t21976),(3,t21977),(4,t21978),(6,t21979),(8,t21980)])
theorem t10629_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,5,0,7,6] [] [] t10629 = true := by
  dsimp only [t10629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21975_ok,t21976_ok,t21977_ok,t21978_ok,t21979_ok,t21980_ok]
  decide +kernel
def t10628 : CertTree := (.dual 20 [(1,p 0x2e5a922d482649cc44d2c418820c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(1,p 0x2e5a922d482641cc3cd24418820c2),(2,p 0xa528294a)] [])
theorem t10628_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,5,7,0,6] [] [] t10628 = true := by
  decide +kernel
def t10627 : CertTree := (.dual 4999 [(156,p 0x2eb96940b49c5a4c4d13c718838c2),(417,p 0x2eb94940949c4a4c44b24418820c2),(52,p 0x2e4a523491c318818c2)] [])
theorem t10627_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,7,5,0,0,6] [] [] t10627 = true := by
  decide +kernel
def t10626 : CertTree := (.dual 10003 [(741,p 0x2eb96941728e612728f34618830c2),(370,p 0x5d525280e73891c318818c2)] [])
theorem t10626_ok : checkTreeNode 12 85 8 [1,2,0,0,7,4,0,5,0,0,6] [] [] t10626 = true := by
  decide +kernel
def t10625 : CertTree := (.dual 10003 [(417,p 0x2eb9694172ce622414834618830c2),(833,p 0x2eb96941120e61e314824418820c2),(833,p 0x5294)] [])
theorem t10625_ok : checkTreeNode 12 85 8 [1,2,0,7,0,4,0,5,0,0,6] [] [] t10625 = true := by
  decide +kernel
def t10624 : CertTree := (.dual 10004 [(213,p 0x2eb96941524e62278c41862083102),(1064,p 0x2eb96941120e61e68841842082102),(851,p 0x2e99294111ce61a2108),(212,p 0xa528294a)] [])
theorem t10624_ok : checkTreeNode 12 85 8 [1,2,7,0,0,4,0,5,0,0,6] [] [] t10624 = true := by
  decide +kernel
def t10623 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t10623_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,5,0,0,6] [7] [] t10623 = true := by
  decide +kernel
def t10622 : CertTree := (.branch false t21969 [(2,t21970),(3,t21971),(4,t21972),(7,t21973),(8,t21974)])
theorem t10622_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,5,0,0,7,6] [] [] t10622 = true := by
  dsimp only [t10622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21969_ok,t21970_ok,t21971_ok,t21972_ok,t21973_ok,t21974_ok]
  decide +kernel
def t10621 : CertTree := (.branch false t21963 [(2,t21964),(3,t21965),(4,t21966),(7,t21967),(9,t21968)])
theorem t10621_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,5,0,7,0,6] [] [] t10621 = true := by
  dsimp only [t10621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21963_ok,t21964_ok,t21965_ok,t21966_ok,t21967_ok,t21968_ok]
  decide +kernel
def t10620 : CertTree := (.dual 4999 [(156,p 0x2eb96940b49c5a4c4d13c718838c2),(417,p 0x2eb94940949c4a4c44b24418820c2),(52,p 0x2e4a523491c318818c2)] [])
theorem t10620_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,5,7,0,0,6] [] [] t10620 = true := by
  decide +kernel
def t10619 : CertTree := (.dual 9999 [(476,p 0x2ebae5a0e2d061482913c718838c2),(476,p 0xbae990838b1c318818c2),(477,p 0xbae890838b1c318818c2)] [])
theorem t10619_ok : checkTreeNode 12 85 8 [1,2,0,0,7,4,5,0,0,0,6] [] [] t10619 = true := by
  decide +kernel
def t10618 : CertTree := (.dual 9996 [(333,p 0x2ebae5a0e2d0626414834618830c2),(1000,p 0x2ebaa420e21061e314824418820c2),(667,p 0x2a4a52)] [])
theorem t10618_ok : checkTreeNode 12 85 8 [1,2,0,7,0,4,5,0,0,0,6] [] [] t10618 = true := by
  decide +kernel
def t10617 : CertTree := (.conflictDup 1 3 5 7)
theorem t10617_ok : checkTreeNode 12 85 8 [1,2,7,0,0,4,5,0,0,0,6] [] [] t10617 = true := by
  decide +kernel
def t10616 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t10616_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,5,0,0,0,6] [7] [] t10616 = true := by
  decide +kernel
def t10615 : CertTree := (.branch false t21957 [(2,t21958),(3,t21959),(6,t21960),(7,t21961),(8,t21962)])
theorem t10615_ok : checkTreeNode 12 85 8 [1,2,0,0,5,4,0,0,0,7,6] [] [] t10615 = true := by
  dsimp only [t10615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21957_ok,t21958_ok,t21959_ok,t21960_ok,t21961_ok,t21962_ok]
  decide +kernel
def t10614 : CertTree := (.dual 10003 [(667,p 0x2e5a925d728e612728f34618830c2),(666,p 0x172d492678e730b1c318818c2)] [])
theorem t10614_ok : checkTreeNode 12 85 8 [1,2,0,0,5,4,0,0,7,0,6] [] [] t10614 = true := by
  decide +kernel
def t10613 : CertTree := (.dual 50 [(3,p 0x2eb96941728e612728f34618830c2),(1,p 0x2eb96941524e612728d34618828c2),(1,p 0x175494a039ce1c318818c2)] [])
theorem t10613_ok : checkTreeNode 12 85 8 [1,2,0,0,5,4,0,7,0,0,6] [] [] t10613 = true := by
  decide +kernel
def t10612 : CertTree := (.dual 9999 [(476,p 0x2ebae5a0e2d061482913c718838c2),(476,p 0xbae990838b1c318818c2),(477,p 0xbae890838b1c318818c2)] [])
theorem t10612_ok : checkTreeNode 12 85 8 [1,2,0,0,5,4,7,0,0,0,6] [] [] t10612 = true := by
  decide +kernel
def t10611 : CertTree := (.dual 9997 [(833,p 0x2ebaea92730839441c834618830c2),(834,p 0xaa64210),(1666,p 0x2a4a52)] [])
theorem t10611_ok : checkTreeNode 12 85 8 [1,2,0,7,5,4,0,0,0,0,6] [] [] t10611 = true := by
  decide +kernel
def t10610 : CertTree := (.conflictDup 1 3 4 6)
theorem t10610_ok : checkTreeNode 12 85 8 [1,2,7,0,5,4,0,0,0,0,6] [] [] t10610 = true := by
  decide +kernel
def t10609 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t10609_ok : checkTreeNode 12 85 8 [1,2,0,0,5,4,0,0,0,0,6] [7] [] t10609 = true := by
  decide +kernel
def t10608 : CertTree := (.branch false t21951 [(2,t21952),(4,t21953),(6,t21954),(7,t21955),(8,t21956)])
theorem t10608_ok : checkTreeNode 12 85 8 [1,2,0,5,0,4,0,0,0,7,6] [] [] t10608 = true := by
  dsimp only [t10608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21951_ok,t21952_ok,t21953_ok,t21954_ok,t21955_ok,t21956_ok]
  decide +kernel
def t10607 : CertTree := (.dual 34 [(1,p 0x2e5a925d728e622414834618830c2),(1,p 0x2e5a925d524e61e394834518828c2),(2,p 0x2e5a9255320e61e314824418820c2)] [])
theorem t10607_ok : checkTreeNode 12 85 8 [1,2,0,5,0,4,0,0,7,0,6] [] [] t10607 = true := by
  decide +kernel
def t10606 : CertTree := (.dual 9996 [(333,p 0x2eb9694172ce626414834618830c2),(1000,p 0x2eb94941120e61e314824418820c2),(667,p 0x2a4a52)] [])
theorem t10606_ok : checkTreeNode 12 85 8 [1,2,0,5,0,4,0,7,0,0,6] [] [] t10606 = true := by
  decide +kernel
def t10605 : CertTree := (.dual 9996 [(333,p 0x2ebae5a0e2d0626414834618830c2),(1000,p 0x2ebaa420e21061e314824418820c2),(667,p 0x2a4a52)] [])
theorem t10605_ok : checkTreeNode 12 85 8 [1,2,0,5,0,4,7,0,0,0,6] [] [] t10605 = true := by
  decide +kernel
def t10604 : CertTree := (.dual 9997 [(833,p 0x2ebaea92730839441c834618830c2),(834,p 0xaa64210),(1666,p 0x2a4a52)] [])
theorem t10604_ok : checkTreeNode 12 85 8 [1,2,0,5,7,4,0,0,0,0,6] [] [] t10604 = true := by
  decide +kernel
def t10603 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t10603_ok : checkTreeNode 12 85 8 [1,2,7,5,0,4,0,0,0,0,6] [] [] t10603 = true := by
  decide +kernel
def t10602 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t10602_ok : checkTreeNode 12 85 8 [1,2,0,5,0,4,0,0,0,0,6] [7] [] t10602 = true := by
  decide +kernel
def t4355 : CertTree := (.branch false t10623 [(2,t10624),(3,t10625),(4,t10626),(6,t10627),(8,t10628),(9,t10629)])
theorem t4355_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,0,5,0,0,6] [] [] t4355 = true := by
  dsimp only [t4355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10623_ok,t10624_ok,t10625_ok,t10626_ok,t10627_ok,t10628_ok,t10629_ok]
  decide +kernel
def t4354 : CertTree := (.dual 9999 [(196,p 0xb96b5172d282e51cc4cf34618830c2),(196,p 0xb96b5172d282a51cc44f34618830c2),(392,p 0xb96b5172d282641cc44d24418820c2),(392,p 0xb96b5172d282241cc3cd24418820c2),(197,p 0xb96b51525282239cc3491c318818c2)] [])
theorem t4354_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,0,5,0,6,0] [] [] t4354 = true := by
  decide +kernel
def t4353 : CertTree := (.dual 9999 [(435,p 0xbae5a922d482a49cc44d34618828c2),(869,p 0xbae5a922d482641cc44d24418820c2),(1739,p 0x2e5294)] [])
theorem t4353_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,0,5,6,0,0] [] [] t4353 = true := by
  decide +kernel
def t4352 : CertTree := (.dual 9999 [(435,p 0xbaeb96940a49c4a4c44d34618828c2),(869,p 0x5d75cb4a04a4e44d24418820c2),(1739,p 0x2e5294)] [])
theorem t4352_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,6,5,0,0,0] [] [] t4352 = true := by
  decide +kernel
def t4351 : CertTree := (.dual 9999 [(435,p 0xbaeb96941524e610728d34618828c2),(869,p 0xbaeb96941320e610728d24418820c2),(1739,p 0x2e5294)] [])
theorem t4351_ok : checkTreeNode 12 85 7 [1,2,0,0,6,4,0,5,0,0,0] [] [] t4351 = true := by
  decide +kernel
def t4350 : CertTree := (.dual 9999 [(435,p 0xbaeb96941524e622314834618828c2),(869,p 0xbaeb96941320e622314824418820c2),(1739,p 0x2e5294)] [])
theorem t4350_ok : checkTreeNode 12 85 7 [1,2,0,6,0,4,0,5,0,0,0] [] [] t4350 = true := by
  decide +kernel
def t4349 : CertTree := (.dual 9999 [(435,p 0xbaeb96941524e62268c41862082902),(869,p 0xbaeb96941320e62268841842082102),(1739,p 0x2e5294)] [])
theorem t4349_ok : checkTreeNode 12 85 7 [1,2,6,0,0,4,0,5,0,0,0] [] [] t4349 = true := by
  decide +kernel
def t4348 : CertTree := (.dual 48 [(2,p 0x175d72d282e49cc44f34518828c2),(1,p 0x175d72d282641cc3cd2c418820c2),(2,p 0x175d72d282241cc3cd24418820c2),(3,p 0x5d72d292239cc34b1c318818c2),(1,p 0x2e5a941ce7162108),(15,p 0x5ad6)] [])
theorem t4348_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,0,5,0,0,0] [6] [] t4348 = true := by
  decide +kernel
def t4347 : CertTree := (.branch false t10616 [(2,t10617),(3,t10618),(4,t10619),(7,t10620),(8,t10621),(9,t10622)])
theorem t4347_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,5,0,0,0,6] [] [] t4347 = true := by
  dsimp only [t4347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10616_ok,t10617_ok,t10618_ok,t10619_ok,t10620_ok,t10621_ok,t10622_ok]
  decide +kernel
def t4346 : CertTree := (.dual 10000 [(294,p 0xb96b5175cb41c5a0c4d13c718838c2),(784,p 0xb96b51754941c420c3cd24418820c2),(197,p 0xb96b5174c841c420c3c91c318818c2),(98,p 0x172d6a2a42103491c318818c2),(490,p 0xb5ac4a52),(1568,p 0x5ad6)] [])
theorem t4346_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,5,0,0,6,0] [] [] t4346 = true := by
  decide +kernel
def t4345 : CertTree := (.dual 10000 [(294,p 0xbae5a925cb41c5a0c4d13c718838c2),(784,p 0xbae5a9254941c420c3cd24418820c2),(197,p 0xbae5a924c841c420c3c91c318818c2),(98,p 0x175ca52442103491c318818c2),(2058,p 0x2e5294)] [])
theorem t4345_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,5,0,6,0,0] [] [] t4345 = true := by
  decide +kernel
def t4344 : CertTree := (.dual 9999 [(435,p 0xbaeb96940a49c4a4c44d34618828c2),(869,p 0x5d75cb4a04a4e44d24418820c2),(1739,p 0x2e5294)] [])
theorem t4344_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,5,6,0,0,0] [] [] t4344 = true := by
  decide +kernel
def t4343 : CertTree := (.dual 10000 [(294,p 0xbaebae5a0e2d061282913c718838c2),(784,p 0x5d75d5250710830d24418820c2),(197,p 0x5d75d321071083091c318818c2),(98,p 0xbaea9084091c318818c2),(490,p 0xbaa4a52),(1568,p 0x2e5294)] [])
theorem t4343_ok : checkTreeNode 12 85 7 [1,2,0,0,6,4,5,0,0,0,0] [] [] t4343 = true := by
  decide +kernel
def t4342 : CertTree := (.dual 10000 [(294,p 0xbaebae5a0e2d062641483c718838c2),(784,p 0xbaebaa4a0e21061e314824418820c2),(197,p 0x2ebae9908388418394a1c318818c2),(98,p 0x5d7548420314a1c318818c2),(490,p 0xbaa4a52),(1568,p 0x2e5294)] [])
theorem t4342_ok : checkTreeNode 12 85 7 [1,2,0,6,0,4,5,0,0,0,0] [] [] t4342 = true := by
  decide +kernel
def t4341 : CertTree := (.conflictDup 0 3 5 7)
theorem t4341_ok : checkTreeNode 12 85 7 [1,2,6,0,0,4,5,0,0,0,0] [] [] t4341 = true := by
  decide +kernel
def t4340 : CertTree := (.dual 48 [(2,p 0x175d75cb41c4a0c44f34518828c2),(1,p 0x175d75c941c420c3cd2c418820c2),(2,p 0x175d75c841c420c3cd24418820c2),(3,p 0xbaeba2420e34b1c318818c2),(1,p 0x2e5a942108162108),(15,p 0x5ad6)] [])
theorem t4340_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,5,0,0,0,0] [6] [] t4340 = true := by
  decide +kernel
def t4339 : CertTree := (.branch false t10609 [(2,t10610),(3,t10611),(6,t10612),(7,t10613),(8,t10614),(9,t10615)])
theorem t4339_ok : checkTreeNode 12 85 7 [1,2,0,0,5,4,0,0,0,0,6] [] [] t4339 = true := by
  dsimp only [t4339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10609_ok,t10610_ok,t10611_ok,t10612_ok,t10613_ok,t10614_ok,t10615_ok]
  decide +kernel
def t4338 : CertTree := (.dual 10003 [(667,p 0xb96b5175d728e612728f34618830c2),(666,p 0x5cb5a8aa678e730b1c318818c2),(2000,p 0x5ad6)] [])
theorem t4338_ok : checkTreeNode 12 85 7 [1,2,0,0,5,4,0,0,0,6,0] [] [] t4338 = true := by
  decide +kernel
def t4337 : CertTree := (.dual 10003 [(667,p 0xbae5a925d728e612728f34618830c2),(666,p 0x5d729492678e730b1c318818c2),(2000,p 0x2e5294)] [])
theorem t4337_ok : checkTreeNode 12 85 7 [1,2,0,0,5,4,0,0,6,0,0] [] [] t4337 = true := by
  decide +kernel
def t4336 : CertTree := (.dual 9999 [(435,p 0xbaeb96941524e610728d34618828c2),(869,p 0xbaeb96941320e610728d24418820c2),(1739,p 0x2e5294)] [])
theorem t4336_ok : checkTreeNode 12 85 7 [1,2,0,0,5,4,0,6,0,0,0] [] [] t4336 = true := by
  decide +kernel
def t4335 : CertTree := (.dual 10000 [(294,p 0xbaebae5a0e2d061282913c718838c2),(784,p 0x5d75d5250710830d24418820c2),(197,p 0x5d75d321071083091c318818c2),(98,p 0xbaea9084091c318818c2),(490,p 0xbaa4a52),(1568,p 0x2e5294)] [])
theorem t4335_ok : checkTreeNode 12 85 7 [1,2,0,0,5,4,6,0,0,0,0] [] [] t4335 = true := by
  decide +kernel
def t4334 : CertTree := (.dual 10003 [(667,p 0xbaebaeb94730939439c834618830c2),(666,p 0x2ebaa99e39cc1c318818c2),(2000,p 0x2e5294)] [])
theorem t4334_ok : checkTreeNode 12 85 7 [1,2,0,6,5,4,0,0,0,0,0] [] [] t4334 = true := by
  decide +kernel
def t4333 : CertTree := (.conflictDup 0 3 4 6)
theorem t4333_ok : checkTreeNode 12 85 7 [1,2,6,0,5,4,0,0,0,0,0] [] [] t4333 = true := by
  decide +kernel
def t4332 : CertTree := (.dual 48 [(2,p 0x175d75d724e610728f34518828c2),(1,p 0x175d75d320e60e728d2c418820c2),(2,p 0x175d75d120e60e728d24418820c2),(3,p 0xbaeba288e730b1c318818c2),(1,p 0x2e5a9444739c2108),(15,p 0x5ad6)] [])
theorem t4332_ok : checkTreeNode 12 85 7 [1,2,0,0,5,4,0,0,0,0,0] [6] [] t4332 = true := by
  decide +kernel
def t4331 : CertTree := (.branch false t10602 [(2,t10603),(4,t10604),(6,t10605),(7,t10606),(8,t10607),(9,t10608)])
theorem t4331_ok : checkTreeNode 12 85 7 [1,2,0,5,0,4,0,0,0,0,6] [] [] t4331 = true := by
  dsimp only [t4331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10602_ok,t10603_ok,t10604_ok,t10605_ok,t10606_ok,t10607_ok,t10608_ok]
  decide +kernel
def t4330 : CertTree := (.dual 9997 [(250,p 0xb96b5175d728e622414834618830c2),(83,p 0xb96b5175d524e61e394834618830c2),(500,p 0xb96b5175d320e61e394824418820c2),(500,p 0xb96b51755120e61e314824418820c2)] [])
theorem t4330_ok : checkTreeNode 12 85 7 [1,2,0,5,0,4,0,0,0,6,0] [] [] t4330 = true := by
  decide +kernel
def t4329 : CertTree := (.dual 9997 [(169,p 0xbae5a925d728e626414834618830c2),(113,p 0xbae5a925d524e61e394834618830c2),(509,p 0xbae5a925d320e61e39482c418820c2),(508,p 0xbae5a9255320e61e314824418820c2),(2091,p 0x2e5294)] [])
theorem t4329_ok : checkTreeNode 12 85 7 [1,2,0,5,0,4,0,0,6,0,0] [] [] t4329 = true := by
  decide +kernel
def t4328 : CertTree := (.dual 9999 [(435,p 0xbaeb96941524e622314834618828c2),(869,p 0xbaeb96941320e622314824418820c2),(1739,p 0x2e5294)] [])
theorem t4328_ok : checkTreeNode 12 85 7 [1,2,0,5,0,4,0,6,0,0,0] [] [] t4328 = true := by
  decide +kernel
def t4327 : CertTree := (.dual 10000 [(294,p 0xbaebae5a0e2d062641483c718838c2),(784,p 0xbaebaa4a0e21061e314824418820c2),(197,p 0x2ebae9908388418394a1c318818c2),(98,p 0x5d7548420314a1c318818c2),(490,p 0xbaa4a52),(1568,p 0x2e5294)] [])
theorem t4327_ok : checkTreeNode 12 85 7 [1,2,0,5,0,4,6,0,0,0,0] [] [] t4327 = true := by
  decide +kernel
def t4326 : CertTree := (.dual 10003 [(667,p 0xbaebaeb94730939439c834618830c2),(666,p 0x2ebaa99e39cc1c318818c2),(2000,p 0x2e5294)] [])
theorem t4326_ok : checkTreeNode 12 85 7 [1,2,0,5,6,4,0,0,0,0,0] [] [] t4326 = true := by
  decide +kernel
def t4325 : CertTree := (.dual 48 [(2,p 0xbaebaeb9273111ca40c51852882942),(1,p 0x2ebaeba641cc3c62902946),(2,p 0x175d75d120e61e3148),(3,p 0x175d74511ce61a2948),(1,p 0x2e5a9444739c294a),(15,p 0x5ad6)] [])
theorem t4325_ok : checkTreeNode 12 85 7 [1,2,6,5,0,4,0,0,0,0,0] [] [] t4325 = true := by
  decide +kernel
def t4324 : CertTree := (.dual 48 [(2,p 0x175d75d724e622394834518828c2),(1,p 0x175d75d320e61e31482c418820c2),(2,p 0x175d75d120e61e314824418820c2),(3,p 0x175d74511ce61a29481c318818c2),(1,p 0x2e5a9444739c294a),(15,p 0x5ad6)] [])
theorem t4324_ok : checkTreeNode 12 85 7 [1,2,0,5,0,4,0,0,0,0,0] [6] [] t4324 = true := by
  decide +kernel
def t1525 : CertTree := (.branch false t4348 [(2,t4349),(3,t4350),(4,t4351),(6,t4352),(8,t4353),(9,t4354),(10,t4355)])
theorem t1525_ok : checkTreeNode 12 85 6 [1,2,0,0,0,4,0,5,0,0,0] [] [] t1525 = true := by
  dsimp only [t1525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4348_ok,t4349_ok,t4350_ok,t4351_ok,t4352_ok,t4353_ok,t4354_ok,t4355_ok]
  decide +kernel
def t1524 : CertTree := (.branch false t4340 [(2,t4341),(3,t4342),(4,t4343),(7,t4344),(8,t4345),(9,t4346),(10,t4347)])
theorem t1524_ok : checkTreeNode 12 85 6 [1,2,0,0,0,4,5,0,0,0,0] [] [] t1524 = true := by
  dsimp only [t1524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4340_ok,t4341_ok,t4342_ok,t4343_ok,t4344_ok,t4345_ok,t4346_ok,t4347_ok]
  decide +kernel
def t1523 : CertTree := (.branch false t4332 [(2,t4333),(3,t4334),(6,t4335),(7,t4336),(8,t4337),(9,t4338),(10,t4339)])
theorem t1523_ok : checkTreeNode 12 85 6 [1,2,0,0,5,4,0,0,0,0,0] [] [] t1523 = true := by
  dsimp only [t1523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4332_ok,t4333_ok,t4334_ok,t4335_ok,t4336_ok,t4337_ok,t4338_ok,t4339_ok]
  decide +kernel
def t1522 : CertTree := (.branch false t4324 [(2,t4325),(4,t4326),(6,t4327),(7,t4328),(8,t4329),(9,t4330),(10,t4331)])
theorem t1522_ok : checkTreeNode 12 85 6 [1,2,0,5,0,4,0,0,0,0,0] [] [] t1522 = true := by
  dsimp only [t1522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4324_ok,t4325_ok,t4326_ok,t4327_ok,t4328_ok,t4329_ok,t4330_ok,t4331_ok]
  decide +kernel
end Pure12L85
