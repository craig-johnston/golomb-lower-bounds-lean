import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186948 : CertTree := (.conflictDup 4 6 6 8)
theorem t186948_ok : checkTreeNode 12 85 14 [1,2,0,5,7,13,11,9,8,6,4] [] [] t186948 = true := by
  decide +kernel
def t186947 : CertTree := (.conflictDup 2 4 8 11)
theorem t186947_ok : checkTreeNode 12 85 14 [1,2,13,5,7,0,11,9,8,6,4] [] [] t186947 = true := by
  decide +kernel
def t186946 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186946_ok : checkTreeNode 12 85 14 [1,2,0,5,7,0,11,9,8,6,4] [13] [] t186946 = true := by
  decide +kernel
def t186945 : CertTree := (.conflictDup 4 7 7 11)
theorem t186945_ok : checkTreeNode 12 85 14 [1,2,0,5,7,13,9,11,8,6,4] [] [] t186945 = true := by
  decide +kernel
def t186944 : CertTree := (.conflictDup 2 4 8 11)
theorem t186944_ok : checkTreeNode 12 85 14 [1,2,13,5,7,0,9,11,8,6,4] [] [] t186944 = true := by
  decide +kernel
def t186943 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186943_ok : checkTreeNode 12 85 14 [1,2,0,5,7,0,9,11,8,6,4] [13] [] t186943 = true := by
  decide +kernel
def t186942 : CertTree := (.conflictDup 4 7 7 11)
theorem t186942_ok : checkTreeNode 12 85 14 [1,2,0,5,7,9,13,11,8,6,4] [] [] t186942 = true := by
  decide +kernel
def t186941 : CertTree := (.conflictDup 2 4 8 11)
theorem t186941_ok : checkTreeNode 12 85 14 [1,2,13,5,7,9,0,11,8,6,4] [] [] t186941 = true := by
  decide +kernel
def t186940 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186940_ok : checkTreeNode 12 85 14 [1,2,0,5,7,9,0,11,8,6,4] [13] [] t186940 = true := by
  decide +kernel
def t186939 : CertTree := (.conflictDup 4 7 7 10)
theorem t186939_ok : checkTreeNode 12 85 14 [1,2,0,5,7,9,11,13,8,6,4] [] [] t186939 = true := by
  decide +kernel
def t186938 : CertTree := (.conflictDup 2 4 8 11)
theorem t186938_ok : checkTreeNode 12 85 14 [1,2,13,5,7,9,11,0,8,6,4] [] [] t186938 = true := by
  decide +kernel
def t186937 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186937_ok : checkTreeNode 12 85 14 [1,2,0,5,7,9,11,0,8,6,4] [13] [] t186937 = true := by
  decide +kernel
def t186936 : CertTree := (.conflictDup 3 6 8 11)
theorem t186936_ok : checkTreeNode 12 85 14 [1,2,0,5,7,11,9,8,13,6,4] [] [] t186936 = true := by
  decide +kernel
def t186935 : CertTree := (.conflictDup 0 5 5 8)
theorem t186935_ok : checkTreeNode 12 85 14 [1,2,13,5,7,11,9,8,0,6,4] [] [] t186935 = true := by
  decide +kernel
def t186934 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186934_ok : checkTreeNode 12 85 14 [1,2,0,5,7,11,9,8,0,6,4] [13] [] t186934 = true := by
  decide +kernel
def t186933 : CertTree := (.conflictDup 6 8 8 10)
theorem t186933_ok : checkTreeNode 12 85 14 [1,2,0,5,7,9,11,8,13,6,4] [] [] t186933 = true := by
  decide +kernel
def t186932 : CertTree := (.conflictDup 0 5 5 8)
theorem t186932_ok : checkTreeNode 12 85 14 [1,2,13,5,7,9,11,8,0,6,4] [] [] t186932 = true := by
  decide +kernel
def t186931 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186931_ok : checkTreeNode 12 85 14 [1,2,0,5,7,9,11,8,0,6,4] [13] [] t186931 = true := by
  decide +kernel
def t186930 : CertTree := (.conflictDup 3 6 8 11)
theorem t186930_ok : checkTreeNode 12 85 14 [1,2,0,5,7,11,8,9,13,6,4] [] [] t186930 = true := by
  decide +kernel
def t186929 : CertTree := (.conflictDup 0 5 5 8)
theorem t186929_ok : checkTreeNode 12 85 14 [1,2,13,5,7,11,8,9,0,6,4] [] [] t186929 = true := by
  decide +kernel
def t186928 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186928_ok : checkTreeNode 12 85 14 [1,2,0,5,7,11,8,9,0,6,4] [13] [] t186928 = true := by
  decide +kernel
def t186927 : CertTree := (.conflictDup 6 8 8 10)
theorem t186927_ok : checkTreeNode 12 85 14 [1,2,0,5,7,9,8,11,13,6,4] [] [] t186927 = true := by
  decide +kernel
def t186926 : CertTree := (.conflictDup 0 5 5 8)
theorem t186926_ok : checkTreeNode 12 85 14 [1,2,13,5,7,9,8,11,0,6,4] [] [] t186926 = true := by
  decide +kernel
def t186925 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186925_ok : checkTreeNode 12 85 14 [1,2,0,5,7,9,8,11,0,6,4] [13] [] t186925 = true := by
  decide +kernel
def t158718 : CertTree := (.conflictDup 4 6 8 11)
theorem t158718_ok : checkTreeNode 12 85 13 [1,2,0,5,12,9,7,8,11,6,4] [] [] t158718 = true := by
  decide +kernel
def t158717 : CertTree := (.conflictDup 2 4 8 10)
theorem t158717_ok : checkTreeNode 12 85 13 [1,2,12,5,0,9,7,8,11,6,4] [] [] t158717 = true := by
  decide +kernel
def t158716 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158716_ok : checkTreeNode 12 85 13 [1,2,0,5,0,9,7,8,11,6,4] [12] [] t158716 = true := by
  decide +kernel
def t158715 : CertTree := (.conflictDup 4 6 8 11)
theorem t158715_ok : checkTreeNode 12 85 13 [1,2,0,5,9,12,7,8,11,6,4] [] [] t158715 = true := by
  decide +kernel
def t158714 : CertTree := (.conflictDup 2 4 8 10)
theorem t158714_ok : checkTreeNode 12 85 13 [1,2,12,5,9,0,7,8,11,6,4] [] [] t158714 = true := by
  decide +kernel
def t158713 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158713_ok : checkTreeNode 12 85 13 [1,2,0,5,9,0,7,8,11,6,4] [12] [] t158713 = true := by
  decide +kernel
def t158712 : CertTree := (.conflictDup 5 7 8 10)
theorem t158712_ok : checkTreeNode 12 85 13 [1,2,0,5,9,11,7,8,12,6,4] [] [] t158712 = true := by
  decide +kernel
def t158711 : CertTree := (.conflictDup 0 3 6 8)
theorem t158711_ok : checkTreeNode 12 85 13 [1,2,12,5,9,11,7,8,0,6,4] [] [] t158711 = true := by
  decide +kernel
def t158710 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158710_ok : checkTreeNode 12 85 13 [1,2,0,5,9,11,7,8,0,6,4] [12] [] t158710 = true := by
  decide +kernel
def t158709 : CertTree := (.conflictDup 3 5 8 10)
theorem t158709_ok : checkTreeNode 12 85 13 [1,2,0,5,12,8,7,9,11,6,4] [] [] t158709 = true := by
  decide +kernel
def t158708 : CertTree := (.conflictDup 2 4 8 10)
theorem t158708_ok : checkTreeNode 12 85 13 [1,2,12,5,0,8,7,9,11,6,4] [] [] t158708 = true := by
  decide +kernel
def t158707 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158707_ok : checkTreeNode 12 85 13 [1,2,0,5,0,8,7,9,11,6,4] [12] [] t158707 = true := by
  decide +kernel
def t158706 : CertTree := (.conflictDup 3 6 8 11)
theorem t158706_ok : checkTreeNode 12 85 13 [1,2,0,5,9,8,7,11,12,6,4] [] [] t158706 = true := by
  decide +kernel
def t158705 : CertTree := (.conflictDup 2 5 5 8)
theorem t158705_ok : checkTreeNode 12 85 13 [1,2,12,5,9,8,7,11,0,6,4] [] [] t158705 = true := by
  decide +kernel
def t158704 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158704_ok : checkTreeNode 12 85 13 [1,2,0,5,9,8,7,11,0,6,4] [12] [] t158704 = true := by
  decide +kernel
def t158703 : CertTree := (.conflictDup 5 7 8 11)
theorem t158703_ok : checkTreeNode 12 85 13 [1,2,0,5,8,12,7,11,9,6,4] [] [] t158703 = true := by
  decide +kernel
def t158702 : CertTree := (.conflictDup 1 4 8 11)
theorem t158702_ok : checkTreeNode 12 85 13 [1,2,12,5,8,0,7,11,9,6,4] [] [] t158702 = true := by
  decide +kernel
def t158701 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158701_ok : checkTreeNode 12 85 13 [1,2,0,5,8,0,7,11,9,6,4] [12] [] t158701 = true := by
  decide +kernel
def t158700 : CertTree := (.conflictDup 4 6 7 9)
theorem t158700_ok : checkTreeNode 12 85 13 [1,2,0,5,8,12,7,9,11,6,4] [] [] t158700 = true := by
  decide +kernel
def t158699 : CertTree := (.conflictDup 2 4 8 10)
theorem t158699_ok : checkTreeNode 12 85 13 [1,2,12,5,8,0,7,9,11,6,4] [] [] t158699 = true := by
  decide +kernel
def t158698 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158698_ok : checkTreeNode 12 85 13 [1,2,0,5,8,0,7,9,11,6,4] [12] [] t158698 = true := by
  decide +kernel
def t158697 : CertTree := (.conflictDup 5 7 8 10)
theorem t158697_ok : checkTreeNode 12 85 13 [1,2,0,5,8,11,7,9,12,6,4] [] [] t158697 = true := by
  decide +kernel
def t158696 : CertTree := (.conflictDup 1 5 5 8)
theorem t158696_ok : checkTreeNode 12 85 13 [1,2,12,5,8,11,7,9,0,6,4] [] [] t158696 = true := by
  decide +kernel
def t158695 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158695_ok : checkTreeNode 12 85 13 [1,2,0,5,8,11,7,9,0,6,4] [12] [] t158695 = true := by
  decide +kernel
def t158694 : CertTree := (.conflictDup 3 6 8 11)
theorem t158694_ok : checkTreeNode 12 85 13 [1,2,0,5,8,9,7,11,12,6,4] [] [] t158694 = true := by
  decide +kernel
def t158693 : CertTree := (.conflictDup 1 5 5 8)
theorem t158693_ok : checkTreeNode 12 85 13 [1,2,12,5,8,9,7,11,0,6,4] [] [] t158693 = true := by
  decide +kernel
def t158692 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158692_ok : checkTreeNode 12 85 13 [1,2,0,5,8,9,7,11,0,6,4] [12] [] t158692 = true := by
  decide +kernel
def t158691 : CertTree := (.conflictDup 4 6 7 9)
theorem t158691_ok : checkTreeNode 12 85 13 [1,2,0,5,12,7,9,11,8,6,4] [] [] t158691 = true := by
  decide +kernel
def t158690 : CertTree := (.conflictDup 1 3 8 10)
theorem t158690_ok : checkTreeNode 12 85 13 [1,2,12,5,0,7,9,11,8,6,4] [] [] t158690 = true := by
  decide +kernel
def t158689 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158689_ok : checkTreeNode 12 85 13 [1,2,0,5,0,7,9,11,8,6,4] [12] [] t158689 = true := by
  decide +kernel
def t158688 : CertTree := (.conflictDup 5 7 8 10)
theorem t158688_ok : checkTreeNode 12 85 13 [1,2,0,5,9,7,11,8,12,6,4] [] [] t158688 = true := by
  decide +kernel
def t158687 : CertTree := (.conflictDup 1 4 6 8)
theorem t158687_ok : checkTreeNode 12 85 13 [1,2,12,5,9,7,11,8,0,6,4] [] [] t158687 = true := by
  decide +kernel
def t158686 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158686_ok : checkTreeNode 12 85 13 [1,2,0,5,9,7,11,8,0,6,4] [12] [] t158686 = true := by
  decide +kernel
def t158685 : CertTree := (.conflictDup 4 6 8 10)
theorem t158685_ok : checkTreeNode 12 85 13 [1,2,0,5,11,7,8,9,12,6,4] [] [] t158685 = true := by
  decide +kernel
def t158684 : CertTree := (.conflictDup 2 4 6 8)
theorem t158684_ok : checkTreeNode 12 85 13 [1,2,12,5,11,7,8,9,0,6,4] [] [] t158684 = true := by
  decide +kernel
def t158683 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158683_ok : checkTreeNode 12 85 13 [1,2,0,5,11,7,8,9,0,6,4] [12] [] t158683 = true := by
  decide +kernel
def t158682 : CertTree := (.conflictDup 3 7 7 10)
theorem t158682_ok : checkTreeNode 12 85 13 [1,2,0,5,9,7,8,11,12,6,4] [] [] t158682 = true := by
  decide +kernel
def t158681 : CertTree := (.conflictDup 1 4 6 8)
theorem t158681_ok : checkTreeNode 12 85 13 [1,2,12,5,9,7,8,11,0,6,4] [] [] t158681 = true := by
  decide +kernel
def t158680 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158680_ok : checkTreeNode 12 85 13 [1,2,0,5,9,7,8,11,0,6,4] [12] [] t158680 = true := by
  decide +kernel
def t158679 : CertTree := (.conflictDup 6 8 8 11)
theorem t158679_ok : checkTreeNode 12 85 13 [1,2,0,5,8,7,9,12,11,6,4] [] [] t158679 = true := by
  decide +kernel
def t158678 : CertTree := (.conflictDup 2 4 8 10)
theorem t158678_ok : checkTreeNode 12 85 13 [1,2,12,5,8,7,9,0,11,6,4] [] [] t158678 = true := by
  decide +kernel
def t158677 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158677_ok : checkTreeNode 12 85 13 [1,2,0,5,8,7,9,0,11,6,4] [12] [] t158677 = true := by
  decide +kernel
def t158676 : CertTree := (.branch false t186946 [(2,t186947),(5,t186948)])
theorem t158676_ok : checkTreeNode 12 85 13 [1,2,0,5,7,0,11,9,8,6,4] [] [] t158676 = true := by
  dsimp only [t158676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186946_ok,t186947_ok,t186948_ok]
  decide +kernel
def t158675 : CertTree := (.branch false t186943 [(2,t186944),(5,t186945)])
theorem t158675_ok : checkTreeNode 12 85 13 [1,2,0,5,7,0,9,11,8,6,4] [] [] t158675 = true := by
  dsimp only [t158675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186943_ok,t186944_ok,t186945_ok]
  decide +kernel
def t158674 : CertTree := (.branch false t186940 [(2,t186941),(6,t186942)])
theorem t158674_ok : checkTreeNode 12 85 13 [1,2,0,5,7,9,0,11,8,6,4] [] [] t158674 = true := by
  dsimp only [t158674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186940_ok,t186941_ok,t186942_ok]
  decide +kernel
def t158673 : CertTree := (.branch false t186937 [(2,t186938),(7,t186939)])
theorem t158673_ok : checkTreeNode 12 85 13 [1,2,0,5,7,9,11,0,8,6,4] [] [] t158673 = true := by
  dsimp only [t158673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186937_ok,t186938_ok,t186939_ok]
  decide +kernel
def t158672 : CertTree := (.branch false t186934 [(2,t186935),(8,t186936)])
theorem t158672_ok : checkTreeNode 12 85 13 [1,2,0,5,7,11,9,8,0,6,4] [] [] t158672 = true := by
  dsimp only [t158672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186934_ok,t186935_ok,t186936_ok]
  decide +kernel
def t158671 : CertTree := (.branch false t186931 [(2,t186932),(8,t186933)])
theorem t158671_ok : checkTreeNode 12 85 13 [1,2,0,5,7,9,11,8,0,6,4] [] [] t158671 = true := by
  dsimp only [t158671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186931_ok,t186932_ok,t186933_ok]
  decide +kernel
def t158670 : CertTree := (.branch false t186928 [(2,t186929),(8,t186930)])
theorem t158670_ok : checkTreeNode 12 85 13 [1,2,0,5,7,11,8,9,0,6,4] [] [] t158670 = true := by
  dsimp only [t158670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186928_ok,t186929_ok,t186930_ok]
  decide +kernel
def t158669 : CertTree := (.branch false t186925 [(2,t186926),(8,t186927)])
theorem t158669_ok : checkTreeNode 12 85 13 [1,2,0,5,7,9,8,11,0,6,4] [] [] t158669 = true := by
  dsimp only [t158669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186925_ok,t186926_ok,t186927_ok]
  decide +kernel
def t119507 : CertTree := (.conflictDup 5 7 8 11)
theorem t119507_ok : checkTreeNode 12 85 12 [1,2,0,5,0,11,7,9,8,6,4] [] [] t119507 = true := by
  decide +kernel
def t119506 : CertTree := (.conflictDup 3 5 6 8)
theorem t119506_ok : checkTreeNode 12 85 12 [1,2,0,5,11,0,7,9,8,6,4] [] [] t119506 = true := by
  decide +kernel
def t119505 : CertTree := (.conflictDup 1 4 8 11)
theorem t119505_ok : checkTreeNode 12 85 12 [1,2,11,5,0,0,7,9,8,6,4] [] [] t119505 = true := by
  decide +kernel
def t119504 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t119504_ok : checkTreeNode 12 85 12 [1,2,0,5,0,0,7,9,8,6,4] [11] [] t119504 = true := by
  decide +kernel
def t119503 : CertTree := (.conflictDup 6 8 8 11)
theorem t119503_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,7,11,8,6,4] [] [] t119503 = true := by
  decide +kernel
def t119502 : CertTree := (.conflictDup 3 5 5 7)
theorem t119502_ok : checkTreeNode 12 85 12 [1,2,0,5,11,9,7,0,8,6,4] [] [] t119502 = true := by
  decide +kernel
def t119501 : CertTree := (.conflictDup 1 4 8 11)
theorem t119501_ok : checkTreeNode 12 85 12 [1,2,11,5,0,9,7,0,8,6,4] [] [] t119501 = true := by
  decide +kernel
def t119500 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t119500_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,7,0,8,6,4] [11] [] t119500 = true := by
  decide +kernel
def t119499 : CertTree := (.branch false t158716 [(2,t158717),(4,t158718)])
theorem t119499_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,7,8,11,6,4] [] [] t119499 = true := by
  dsimp only [t119499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158716_ok,t158717_ok,t158718_ok]
  decide +kernel
def t119498 : CertTree := (.conflictDup 3 5 5 7)
theorem t119498_ok : checkTreeNode 12 85 12 [1,2,0,5,11,9,7,8,0,6,4] [] [] t119498 = true := by
  decide +kernel
def t119497 : CertTree := (.conflictDup 2 4 5 7)
theorem t119497_ok : checkTreeNode 12 85 12 [1,2,11,5,0,9,7,8,0,6,4] [] [] t119497 = true := by
  decide +kernel
def t119496 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119496_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,7,8,0,6,4] [11] [] t119496 = true := by
  decide +kernel
def t119495 : CertTree := (.branch false t158713 [(2,t158714),(5,t158715)])
theorem t119495_ok : checkTreeNode 12 85 12 [1,2,0,5,9,0,7,8,11,6,4] [] [] t119495 = true := by
  dsimp only [t119495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158713_ok,t158714_ok,t158715_ok]
  decide +kernel
def t119494 : CertTree := (.branch false t158710 [(2,t158711),(8,t158712)])
theorem t119494_ok : checkTreeNode 12 85 12 [1,2,0,5,9,11,7,8,0,6,4] [] [] t119494 = true := by
  dsimp only [t119494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158710_ok,t158711_ok,t158712_ok]
  decide +kernel
def t119493 : CertTree := (.conflictDup 0 3 3 5)
theorem t119493_ok : checkTreeNode 12 85 12 [1,2,11,5,9,0,7,8,0,6,4] [] [] t119493 = true := by
  decide +kernel
def t119492 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119492_ok : checkTreeNode 12 85 12 [1,2,0,5,9,0,7,8,0,6,4] [11] [] t119492 = true := by
  decide +kernel
def t119491 : CertTree := (.branch false t158707 [(2,t158708),(4,t158709)])
theorem t119491_ok : checkTreeNode 12 85 12 [1,2,0,5,0,8,7,9,11,6,4] [] [] t119491 = true := by
  dsimp only [t119491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158707_ok,t158708_ok,t158709_ok]
  decide +kernel
def t119490 : CertTree := (.conflictDup 3 5 6 8)
theorem t119490_ok : checkTreeNode 12 85 12 [1,2,0,5,11,8,7,9,0,6,4] [] [] t119490 = true := by
  decide +kernel
def t119489 : CertTree := (.conflictDup 2 4 6 8)
theorem t119489_ok : checkTreeNode 12 85 12 [1,2,11,5,0,8,7,9,0,6,4] [] [] t119489 = true := by
  decide +kernel
def t119488 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119488_ok : checkTreeNode 12 85 12 [1,2,0,5,0,8,7,9,0,6,4] [11] [] t119488 = true := by
  decide +kernel
def t119487 : CertTree := (.conflictDup 4 6 8 10)
theorem t119487_ok : checkTreeNode 12 85 12 [1,2,0,5,9,8,7,0,11,6,4] [] [] t119487 = true := by
  decide +kernel
def t119486 : CertTree := (.branch false t158704 [(2,t158705),(8,t158706)])
theorem t119486_ok : checkTreeNode 12 85 12 [1,2,0,5,9,8,7,11,0,6,4] [] [] t119486 = true := by
  dsimp only [t119486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158704_ok,t158705_ok,t158706_ok]
  decide +kernel
def t119485 : CertTree := (.conflictDup 0 3 3 5)
theorem t119485_ok : checkTreeNode 12 85 12 [1,2,11,5,9,8,7,0,0,6,4] [] [] t119485 = true := by
  decide +kernel
def t119484 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119484_ok : checkTreeNode 12 85 12 [1,2,0,5,9,8,7,0,0,6,4] [11] [] t119484 = true := by
  decide +kernel
def t119483 : CertTree := (.branch false t158701 [(2,t158702),(5,t158703)])
theorem t119483_ok : checkTreeNode 12 85 12 [1,2,0,5,8,0,7,11,9,6,4] [] [] t119483 = true := by
  dsimp only [t119483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158701_ok,t158702_ok,t158703_ok]
  decide +kernel
def t119482 : CertTree := (.conflictDup 4 6 8 11)
theorem t119482_ok : checkTreeNode 12 85 12 [1,2,0,5,8,11,7,0,9,6,4] [] [] t119482 = true := by
  decide +kernel
def t119481 : CertTree := (.conflictDup 0 4 8 11)
theorem t119481_ok : checkTreeNode 12 85 12 [1,2,11,5,8,0,7,0,9,6,4] [] [] t119481 = true := by
  decide +kernel
def t119480 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t119480_ok : checkTreeNode 12 85 12 [1,2,0,5,8,0,7,0,9,6,4] [11] [] t119480 = true := by
  decide +kernel
def t119479 : CertTree := (.branch false t158698 [(2,t158699),(5,t158700)])
theorem t119479_ok : checkTreeNode 12 85 12 [1,2,0,5,8,0,7,9,11,6,4] [] [] t119479 = true := by
  dsimp only [t119479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158698_ok,t158699_ok,t158700_ok]
  decide +kernel
def t119478 : CertTree := (.branch false t158695 [(2,t158696),(8,t158697)])
theorem t119478_ok : checkTreeNode 12 85 12 [1,2,0,5,8,11,7,9,0,6,4] [] [] t119478 = true := by
  dsimp only [t119478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158695_ok,t158696_ok,t158697_ok]
  decide +kernel
def t119477 : CertTree := (.conflictDup 2 4 6 8)
theorem t119477_ok : checkTreeNode 12 85 12 [1,2,11,5,8,0,7,9,0,6,4] [] [] t119477 = true := by
  decide +kernel
def t119476 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119476_ok : checkTreeNode 12 85 12 [1,2,0,5,8,0,7,9,0,6,4] [11] [] t119476 = true := by
  decide +kernel
def t119475 : CertTree := (.conflictDup 4 6 8 10)
theorem t119475_ok : checkTreeNode 12 85 12 [1,2,0,5,8,9,7,0,11,6,4] [] [] t119475 = true := by
  decide +kernel
def t119474 : CertTree := (.branch false t158692 [(2,t158693),(8,t158694)])
theorem t119474_ok : checkTreeNode 12 85 12 [1,2,0,5,8,9,7,11,0,6,4] [] [] t119474 = true := by
  dsimp only [t119474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158692_ok,t158693_ok,t158694_ok]
  decide +kernel
def t119473 : CertTree := (.conflictDup 2 4 5 7)
theorem t119473_ok : checkTreeNode 12 85 12 [1,2,11,5,8,9,7,0,0,6,4] [] [] t119473 = true := by
  decide +kernel
def t119472 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119472_ok : checkTreeNode 12 85 12 [1,2,0,5,8,9,7,0,0,6,4] [11] [] t119472 = true := by
  decide +kernel
def t119471 : CertTree := (.conflictDup 5 7 8 11)
theorem t119471_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,11,9,8,6,4] [] [] t119471 = true := by
  decide +kernel
def t119470 : CertTree := (.conflictDup 4 6 8 11)
theorem t119470_ok : checkTreeNode 12 85 12 [1,2,0,5,11,7,0,9,8,6,4] [] [] t119470 = true := by
  decide +kernel
def t119469 : CertTree := (.conflictDup 1 4 8 11)
theorem t119469_ok : checkTreeNode 12 85 12 [1,2,11,5,0,7,0,9,8,6,4] [] [] t119469 = true := by
  decide +kernel
def t119468 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119468_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,0,9,8,6,4] [11] [] t119468 = true := by
  decide +kernel
def t119467 : CertTree := (.branch false t158689 [(2,t158690),(4,t158691)])
theorem t119467_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,9,11,8,6,4] [] [] t119467 = true := by
  dsimp only [t119467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158689_ok,t158690_ok,t158691_ok]
  decide +kernel
def t119466 : CertTree := (.conflictDup 4 6 8 11)
theorem t119466_ok : checkTreeNode 12 85 12 [1,2,0,5,11,7,9,0,8,6,4] [] [] t119466 = true := by
  decide +kernel
def t119465 : CertTree := (.conflictDup 1 4 8 11)
theorem t119465_ok : checkTreeNode 12 85 12 [1,2,11,5,0,7,9,0,8,6,4] [] [] t119465 = true := by
  decide +kernel
def t119464 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t119464_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,9,0,8,6,4] [11] [] t119464 = true := by
  decide +kernel
def t119463 : CertTree := (.conflictDup 6 8 8 11)
theorem t119463_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,11,8,9,6,4] [] [] t119463 = true := by
  decide +kernel
def t119462 : CertTree := (.conflictDup 3 6 7 10)
theorem t119462_ok : checkTreeNode 12 85 12 [1,2,0,5,11,7,0,8,9,6,4] [] [] t119462 = true := by
  decide +kernel
def t119461 : CertTree := (.conflictDup 0 4 8 11)
theorem t119461_ok : checkTreeNode 12 85 12 [1,2,11,5,0,7,0,8,9,6,4] [] [] t119461 = true := by
  decide +kernel
def t119460 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119460_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,0,8,9,6,4] [11] [] t119460 = true := by
  decide +kernel
def t119459 : CertTree := (.conflictDup 6 8 8 10)
theorem t119459_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,9,8,11,6,4] [] [] t119459 = true := by
  decide +kernel
def t119458 : CertTree := (.conflictDup 3 5 5 7)
theorem t119458_ok : checkTreeNode 12 85 12 [1,2,0,5,11,7,9,8,0,6,4] [] [] t119458 = true := by
  decide +kernel
def t119457 : CertTree := (.conflictDup 2 4 5 7)
theorem t119457_ok : checkTreeNode 12 85 12 [1,2,11,5,0,7,9,8,0,6,4] [] [] t119457 = true := by
  decide +kernel
def t119456 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119456_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,9,8,0,6,4] [11] [] t119456 = true := by
  decide +kernel
def t119455 : CertTree := (.conflictDup 3 6 8 11)
theorem t119455_ok : checkTreeNode 12 85 12 [1,2,0,5,9,7,0,8,11,6,4] [] [] t119455 = true := by
  decide +kernel
def t119454 : CertTree := (.branch false t158686 [(2,t158687),(8,t158688)])
theorem t119454_ok : checkTreeNode 12 85 12 [1,2,0,5,9,7,11,8,0,6,4] [] [] t119454 = true := by
  dsimp only [t119454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158686_ok,t158687_ok,t158688_ok]
  decide +kernel
def t119453 : CertTree := (.conflictDup 2 4 4 6)
theorem t119453_ok : checkTreeNode 12 85 12 [1,2,11,5,9,7,0,8,0,6,4] [] [] t119453 = true := by
  decide +kernel
def t119452 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119452_ok : checkTreeNode 12 85 12 [1,2,0,5,9,7,0,8,0,6,4] [11] [] t119452 = true := by
  decide +kernel
def t119451 : CertTree := (.conflictDup 6 8 8 10)
theorem t119451_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,8,9,11,6,4] [] [] t119451 = true := by
  decide +kernel
def t119450 : CertTree := (.branch false t158683 [(2,t158684),(8,t158685)])
theorem t119450_ok : checkTreeNode 12 85 12 [1,2,0,5,11,7,8,9,0,6,4] [] [] t119450 = true := by
  dsimp only [t119450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158683_ok,t158684_ok,t158685_ok]
  decide +kernel
def t119449 : CertTree := (.dual 3 [(1,p 0x1525281a2948)] [])
theorem t119449_ok : checkTreeNode 12 85 12 [1,2,11,5,0,7,8,9,0,6,4] [] [] t119449 = true := by
  decide +kernel
def t119448 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119448_ok : checkTreeNode 12 85 12 [1,2,0,5,0,7,8,9,0,6,4] [11] [] t119448 = true := by
  decide +kernel
def t119447 : CertTree := (.conflictDup 3 6 8 11)
theorem t119447_ok : checkTreeNode 12 85 12 [1,2,0,5,9,7,8,0,11,6,4] [] [] t119447 = true := by
  decide +kernel
def t119446 : CertTree := (.branch false t158680 [(2,t158681),(8,t158682)])
theorem t119446_ok : checkTreeNode 12 85 12 [1,2,0,5,9,7,8,11,0,6,4] [] [] t119446 = true := by
  dsimp only [t119446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158680_ok,t158681_ok,t158682_ok]
  decide +kernel
def t119445 : CertTree := (.conflictDup 2 4 4 6)
theorem t119445_ok : checkTreeNode 12 85 12 [1,2,11,5,9,7,8,0,0,6,4] [] [] t119445 = true := by
  decide +kernel
def t119444 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119444_ok : checkTreeNode 12 85 12 [1,2,0,5,9,7,8,0,0,6,4] [11] [] t119444 = true := by
  decide +kernel
def t119443 : CertTree := (.conflictDup 3 6 7 9)
theorem t119443_ok : checkTreeNode 12 85 12 [1,2,0,5,8,7,0,9,11,6,4] [] [] t119443 = true := by
  decide +kernel
def t119442 : CertTree := (.conflictDup 3 6 6 8)
theorem t119442_ok : checkTreeNode 12 85 12 [1,2,0,5,8,7,11,9,0,6,4] [] [] t119442 = true := by
  decide +kernel
def t119441 : CertTree := (.conflictDup 1 3 3 5)
theorem t119441_ok : checkTreeNode 12 85 12 [1,2,11,5,8,7,0,9,0,6,4] [] [] t119441 = true := by
  decide +kernel
def t119440 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119440_ok : checkTreeNode 12 85 12 [1,2,0,5,8,7,0,9,0,6,4] [11] [] t119440 = true := by
  decide +kernel
def t119439 : CertTree := (.branch false t158677 [(2,t158678),(7,t158679)])
theorem t119439_ok : checkTreeNode 12 85 12 [1,2,0,5,8,7,9,0,11,6,4] [] [] t119439 = true := by
  dsimp only [t119439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158677_ok,t158678_ok,t158679_ok]
  decide +kernel
def t119438 : CertTree := (.conflictDup 3 6 6 8)
theorem t119438_ok : checkTreeNode 12 85 12 [1,2,0,5,8,7,9,11,0,6,4] [] [] t119438 = true := by
  decide +kernel
def t119437 : CertTree := (.conflictDup 2 4 5 7)
theorem t119437_ok : checkTreeNode 12 85 12 [1,2,11,5,8,7,9,0,0,6,4] [] [] t119437 = true := by
  decide +kernel
def t119436 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119436_ok : checkTreeNode 12 85 12 [1,2,0,5,8,7,9,0,0,6,4] [11] [] t119436 = true := by
  decide +kernel
def t119435 : CertTree := (.advance 3 5 t158676)
theorem t119435_ok : checkTreeNode 12 85 12 [1,2,0,5,7,0,11,9,8,6,4] [] [] t119435 = true := by
  dsimp only [t119435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158676_ok]
  decide +kernel
def t119434 : CertTree := (.conflictDup 4 6 8 11)
theorem t119434_ok : checkTreeNode 12 85 12 [1,2,0,5,7,11,0,9,8,6,4] [] [] t119434 = true := by
  decide +kernel
def t119433 : CertTree := (.conflictDup 1 4 8 11)
theorem t119433_ok : checkTreeNode 12 85 12 [1,2,11,5,7,0,0,9,8,6,4] [] [] t119433 = true := by
  decide +kernel
def t119432 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t119432_ok : checkTreeNode 12 85 12 [1,2,0,5,7,0,0,9,8,6,4] [11] [] t119432 = true := by
  decide +kernel
def t119431 : CertTree := (.advance 3 5 t158675)
theorem t119431_ok : checkTreeNode 12 85 12 [1,2,0,5,7,0,9,11,8,6,4] [] [] t119431 = true := by
  dsimp only [t119431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158675_ok]
  decide +kernel
def t119430 : CertTree := (.conflictDup 4 6 8 11)
theorem t119430_ok : checkTreeNode 12 85 12 [1,2,0,5,7,11,9,0,8,6,4] [] [] t119430 = true := by
  decide +kernel
def t119429 : CertTree := (.conflictDup 1 4 8 11)
theorem t119429_ok : checkTreeNode 12 85 12 [1,2,11,5,7,0,9,0,8,6,4] [] [] t119429 = true := by
  decide +kernel
def t119428 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t119428_ok : checkTreeNode 12 85 12 [1,2,0,5,7,0,9,0,8,6,4] [11] [] t119428 = true := by
  decide +kernel
def t119427 : CertTree := (.advance 3 5 t158674)
theorem t119427_ok : checkTreeNode 12 85 12 [1,2,0,5,7,9,0,11,8,6,4] [] [] t119427 = true := by
  dsimp only [t119427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158674_ok]
  decide +kernel
def t119426 : CertTree := (.advance 3 5 t158673)
theorem t119426_ok : checkTreeNode 12 85 12 [1,2,0,5,7,9,11,0,8,6,4] [] [] t119426 = true := by
  dsimp only [t119426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158673_ok]
  decide +kernel
def t119425 : CertTree := (.conflictDup 1 4 8 11)
theorem t119425_ok : checkTreeNode 12 85 12 [1,2,11,5,7,9,0,0,8,6,4] [] [] t119425 = true := by
  decide +kernel
def t119424 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t119424_ok : checkTreeNode 12 85 12 [1,2,0,5,7,9,0,0,8,6,4] [11] [] t119424 = true := by
  decide +kernel
def t119423 : CertTree := (.conflictDup 6 8 8 11)
theorem t119423_ok : checkTreeNode 12 85 12 [1,2,0,5,7,0,11,8,9,6,4] [] [] t119423 = true := by
  decide +kernel
def t119422 : CertTree := (.conflictDup 3 6 7 10)
theorem t119422_ok : checkTreeNode 12 85 12 [1,2,0,5,7,11,0,8,9,6,4] [] [] t119422 = true := by
  decide +kernel
def t119421 : CertTree := (.conflictDup 0 4 8 11)
theorem t119421_ok : checkTreeNode 12 85 12 [1,2,11,5,7,0,0,8,9,6,4] [] [] t119421 = true := by
  decide +kernel
def t119420 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t119420_ok : checkTreeNode 12 85 12 [1,2,0,5,7,0,0,8,9,6,4] [11] [] t119420 = true := by
  decide +kernel
def t119419 : CertTree := (.conflictDup 6 8 8 10)
theorem t119419_ok : checkTreeNode 12 85 12 [1,2,0,5,7,0,9,8,11,6,4] [] [] t119419 = true := by
  decide +kernel
def t119418 : CertTree := (.advance 3 5 t158672)
theorem t119418_ok : checkTreeNode 12 85 12 [1,2,0,5,7,11,9,8,0,6,4] [] [] t119418 = true := by
  dsimp only [t119418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158672_ok]
  decide +kernel
def t119417 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t119417_ok : checkTreeNode 12 85 12 [1,2,11,5,7,0,9,8,0,6,4] [] [] t119417 = true := by
  decide +kernel
def t119416 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119416_ok : checkTreeNode 12 85 12 [1,2,0,5,7,0,9,8,0,6,4] [11] [] t119416 = true := by
  decide +kernel
def t119415 : CertTree := (.conflictDup 3 6 8 11)
theorem t119415_ok : checkTreeNode 12 85 12 [1,2,0,5,7,9,0,8,11,6,4] [] [] t119415 = true := by
  decide +kernel
def t119414 : CertTree := (.advance 3 5 t158671)
theorem t119414_ok : checkTreeNode 12 85 12 [1,2,0,5,7,9,11,8,0,6,4] [] [] t119414 = true := by
  dsimp only [t119414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158671_ok]
  decide +kernel
def t119413 : CertTree := (.conflictDup 2 4 4 6)
theorem t119413_ok : checkTreeNode 12 85 12 [1,2,11,5,7,9,0,8,0,6,4] [] [] t119413 = true := by
  decide +kernel
def t119412 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119412_ok : checkTreeNode 12 85 12 [1,2,0,5,7,9,0,8,0,6,4] [11] [] t119412 = true := by
  decide +kernel
def t119411 : CertTree := (.conflictDup 6 8 8 11)
theorem t119411_ok : checkTreeNode 12 85 12 [1,2,0,5,7,0,8,11,9,6,4] [] [] t119411 = true := by
  decide +kernel
def t119410 : CertTree := (.conflictDup 5 7 8 11)
theorem t119410_ok : checkTreeNode 12 85 12 [1,2,0,5,7,11,8,0,9,6,4] [] [] t119410 = true := by
  decide +kernel
def t119409 : CertTree := (.conflictDup 0 4 8 11)
theorem t119409_ok : checkTreeNode 12 85 12 [1,2,11,5,7,0,8,0,9,6,4] [] [] t119409 = true := by
  decide +kernel
def t119408 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t119408_ok : checkTreeNode 12 85 12 [1,2,0,5,7,0,8,0,9,6,4] [11] [] t119408 = true := by
  decide +kernel
def t119407 : CertTree := (.conflictDup 6 8 8 10)
theorem t119407_ok : checkTreeNode 12 85 12 [1,2,0,5,7,0,8,9,11,6,4] [] [] t119407 = true := by
  decide +kernel
def t119406 : CertTree := (.advance 3 5 t158670)
theorem t119406_ok : checkTreeNode 12 85 12 [1,2,0,5,7,11,8,9,0,6,4] [] [] t119406 = true := by
  dsimp only [t119406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158670_ok]
  decide +kernel
def t119405 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t119405_ok : checkTreeNode 12 85 12 [1,2,11,5,7,0,8,9,0,6,4] [] [] t119405 = true := by
  decide +kernel
def t119404 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119404_ok : checkTreeNode 12 85 12 [1,2,0,5,7,0,8,9,0,6,4] [11] [] t119404 = true := by
  decide +kernel
def t119403 : CertTree := (.conflictDup 3 6 8 11)
theorem t119403_ok : checkTreeNode 12 85 12 [1,2,0,5,7,9,8,0,11,6,4] [] [] t119403 = true := by
  decide +kernel
def t119402 : CertTree := (.advance 3 5 t158669)
theorem t119402_ok : checkTreeNode 12 85 12 [1,2,0,5,7,9,8,11,0,6,4] [] [] t119402 = true := by
  dsimp only [t119402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158669_ok]
  decide +kernel
def t119401 : CertTree := (.conflictDup 2 4 4 6)
theorem t119401_ok : checkTreeNode 12 85 12 [1,2,11,5,7,9,8,0,0,6,4] [] [] t119401 = true := by
  decide +kernel
def t119400 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119400_ok : checkTreeNode 12 85 12 [1,2,0,5,7,9,8,0,0,6,4] [11] [] t119400 = true := by
  decide +kernel
def t119399 : CertTree := (.conflictDup 3 6 7 9)
theorem t119399_ok : checkTreeNode 12 85 12 [1,2,0,5,7,8,0,9,11,6,4] [] [] t119399 = true := by
  decide +kernel
def t119398 : CertTree := (.conflictDup 3 6 6 8)
theorem t119398_ok : checkTreeNode 12 85 12 [1,2,0,5,7,8,11,9,0,6,4] [] [] t119398 = true := by
  decide +kernel
def t119397 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t119397_ok : checkTreeNode 12 85 12 [1,2,11,5,7,8,0,9,0,6,4] [] [] t119397 = true := by
  decide +kernel
def t119396 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119396_ok : checkTreeNode 12 85 12 [1,2,0,5,7,8,0,9,0,6,4] [11] [] t119396 = true := by
  decide +kernel
def t119395 : CertTree := (.conflictDup 5 7 8 10)
theorem t119395_ok : checkTreeNode 12 85 12 [1,2,0,5,7,8,9,0,11,6,4] [] [] t119395 = true := by
  decide +kernel
def t119394 : CertTree := (.conflictDup 3 6 6 8)
theorem t119394_ok : checkTreeNode 12 85 12 [1,2,0,5,7,8,9,11,0,6,4] [] [] t119394 = true := by
  decide +kernel
def t119393 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t119393_ok : checkTreeNode 12 85 12 [1,2,11,5,7,8,9,0,0,6,4] [] [] t119393 = true := by
  decide +kernel
def t119392 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119392_ok : checkTreeNode 12 85 12 [1,2,0,5,7,8,9,0,0,6,4] [11] [] t119392 = true := by
  decide +kernel
def t81697 : CertTree := (.branch false t119504 [(2,t119505),(4,t119506),(5,t119507)])
theorem t81697_ok : checkTreeNode 12 85 11 [1,2,0,5,0,0,7,9,8,6,4] [] [] t81697 = true := by
  dsimp only [t81697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119504_ok,t119505_ok,t119506_ok,t119507_ok]
  decide +kernel
def t81696 : CertTree := (.branch false t119500 [(2,t119501),(4,t119502),(7,t119503)])
theorem t81696_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,7,0,8,6,4] [] [] t81696 = true := by
  dsimp only [t81696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119500_ok,t119501_ok,t119502_ok,t119503_ok]
  decide +kernel
def t81695 : CertTree := (.branch false t119496 [(2,t119497),(4,t119498),(8,t119499)])
theorem t81695_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,7,8,0,6,4] [] [] t81695 = true := by
  dsimp only [t81695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119496_ok,t119497_ok,t119498_ok,t119499_ok]
  decide +kernel
def t81694 : CertTree := (.branch false t119492 [(2,t119493),(5,t119494),(8,t119495)])
theorem t81694_ok : checkTreeNode 12 85 11 [1,2,0,5,9,0,7,8,0,6,4] [] [] t81694 = true := by
  dsimp only [t81694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119492_ok,t119493_ok,t119494_ok,t119495_ok]
  decide +kernel
def t81693 : CertTree := (.branch false t119488 [(2,t119489),(4,t119490),(8,t119491)])
theorem t81693_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,7,9,0,6,4] [] [] t81693 = true := by
  dsimp only [t81693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119488_ok,t119489_ok,t119490_ok,t119491_ok]
  decide +kernel
def t81692 : CertTree := (.branch false t119484 [(2,t119485),(7,t119486),(8,t119487)])
theorem t81692_ok : checkTreeNode 12 85 11 [1,2,0,5,9,8,7,0,0,6,4] [] [] t81692 = true := by
  dsimp only [t81692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119484_ok,t119485_ok,t119486_ok,t119487_ok]
  decide +kernel
def t81691 : CertTree := (.branch false t119480 [(2,t119481),(5,t119482),(7,t119483)])
theorem t81691_ok : checkTreeNode 12 85 11 [1,2,0,5,8,0,7,0,9,6,4] [] [] t81691 = true := by
  dsimp only [t81691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119480_ok,t119481_ok,t119482_ok,t119483_ok]
  decide +kernel
def t81690 : CertTree := (.branch false t119476 [(2,t119477),(5,t119478),(8,t119479)])
theorem t81690_ok : checkTreeNode 12 85 11 [1,2,0,5,8,0,7,9,0,6,4] [] [] t81690 = true := by
  dsimp only [t81690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119476_ok,t119477_ok,t119478_ok,t119479_ok]
  decide +kernel
def t81689 : CertTree := (.branch false t119472 [(2,t119473),(7,t119474),(8,t119475)])
theorem t81689_ok : checkTreeNode 12 85 11 [1,2,0,5,8,9,7,0,0,6,4] [] [] t81689 = true := by
  dsimp only [t81689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119472_ok,t119473_ok,t119474_ok,t119475_ok]
  decide +kernel
def t81688 : CertTree := (.branch false t119468 [(2,t119469),(4,t119470),(6,t119471)])
theorem t81688_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,0,9,8,6,4] [] [] t81688 = true := by
  dsimp only [t81688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119468_ok,t119469_ok,t119470_ok,t119471_ok]
  decide +kernel
def t81687 : CertTree := (.branch false t119464 [(2,t119465),(4,t119466),(7,t119467)])
theorem t81687_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,9,0,8,6,4] [] [] t81687 = true := by
  dsimp only [t81687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119464_ok,t119465_ok,t119466_ok,t119467_ok]
  decide +kernel
def t81686 : CertTree := (.branch false t119460 [(2,t119461),(4,t119462),(6,t119463)])
theorem t81686_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,0,8,9,6,4] [] [] t81686 = true := by
  dsimp only [t81686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119460_ok,t119461_ok,t119462_ok,t119463_ok]
  decide +kernel
def t81685 : CertTree := (.branch false t119456 [(2,t119457),(4,t119458),(8,t119459)])
theorem t81685_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,9,8,0,6,4] [] [] t81685 = true := by
  dsimp only [t81685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119456_ok,t119457_ok,t119458_ok,t119459_ok]
  decide +kernel
def t81684 : CertTree := (.branch false t119452 [(2,t119453),(6,t119454),(8,t119455)])
theorem t81684_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,0,8,0,6,4] [] [] t81684 = true := by
  dsimp only [t81684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119452_ok,t119453_ok,t119454_ok,t119455_ok]
  decide +kernel
def t81683 : CertTree := (.branch false t119448 [(2,t119449),(4,t119450),(8,t119451)])
theorem t81683_ok : checkTreeNode 12 85 11 [1,2,0,5,0,7,8,9,0,6,4] [] [] t81683 = true := by
  dsimp only [t81683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119448_ok,t119449_ok,t119450_ok,t119451_ok]
  decide +kernel
def t81682 : CertTree := (.branch false t119444 [(2,t119445),(7,t119446),(8,t119447)])
theorem t81682_ok : checkTreeNode 12 85 11 [1,2,0,5,9,7,8,0,0,6,4] [] [] t81682 = true := by
  dsimp only [t81682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119444_ok,t119445_ok,t119446_ok,t119447_ok]
  decide +kernel
def t81681 : CertTree := (.branch false t119440 [(2,t119441),(6,t119442),(8,t119443)])
theorem t81681_ok : checkTreeNode 12 85 11 [1,2,0,5,8,7,0,9,0,6,4] [] [] t81681 = true := by
  dsimp only [t81681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119440_ok,t119441_ok,t119442_ok,t119443_ok]
  decide +kernel
def t81680 : CertTree := (.branch false t119436 [(2,t119437),(7,t119438),(8,t119439)])
theorem t81680_ok : checkTreeNode 12 85 11 [1,2,0,5,8,7,9,0,0,6,4] [] [] t81680 = true := by
  dsimp only [t81680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119436_ok,t119437_ok,t119438_ok,t119439_ok]
  decide +kernel
def t81679 : CertTree := (.branch false t119432 [(2,t119433),(5,t119434),(6,t119435)])
theorem t81679_ok : checkTreeNode 12 85 11 [1,2,0,5,7,0,0,9,8,6,4] [] [] t81679 = true := by
  dsimp only [t81679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119432_ok,t119433_ok,t119434_ok,t119435_ok]
  decide +kernel
def t81678 : CertTree := (.branch false t119428 [(2,t119429),(5,t119430),(7,t119431)])
theorem t81678_ok : checkTreeNode 12 85 11 [1,2,0,5,7,0,9,0,8,6,4] [] [] t81678 = true := by
  dsimp only [t81678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119428_ok,t119429_ok,t119430_ok,t119431_ok]
  decide +kernel
def t81677 : CertTree := (.branch false t119424 [(2,t119425),(6,t119426),(7,t119427)])
theorem t81677_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,0,0,8,6,4] [] [] t81677 = true := by
  dsimp only [t81677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119424_ok,t119425_ok,t119426_ok,t119427_ok]
  decide +kernel
def t81676 : CertTree := (.branch false t119420 [(2,t119421),(5,t119422),(6,t119423)])
theorem t81676_ok : checkTreeNode 12 85 11 [1,2,0,5,7,0,0,8,9,6,4] [] [] t81676 = true := by
  dsimp only [t81676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119420_ok,t119421_ok,t119422_ok,t119423_ok]
  decide +kernel
def t81675 : CertTree := (.branch false t119416 [(2,t119417),(5,t119418),(8,t119419)])
theorem t81675_ok : checkTreeNode 12 85 11 [1,2,0,5,7,0,9,8,0,6,4] [] [] t81675 = true := by
  dsimp only [t81675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119416_ok,t119417_ok,t119418_ok,t119419_ok]
  decide +kernel
def t81674 : CertTree := (.branch false t119412 [(2,t119413),(6,t119414),(8,t119415)])
theorem t81674_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,0,8,0,6,4] [] [] t81674 = true := by
  dsimp only [t81674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119412_ok,t119413_ok,t119414_ok,t119415_ok]
  decide +kernel
def t81673 : CertTree := (.branch false t119408 [(2,t119409),(5,t119410),(7,t119411)])
theorem t81673_ok : checkTreeNode 12 85 11 [1,2,0,5,7,0,8,0,9,6,4] [] [] t81673 = true := by
  dsimp only [t81673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119408_ok,t119409_ok,t119410_ok,t119411_ok]
  decide +kernel
def t81672 : CertTree := (.branch false t119404 [(2,t119405),(5,t119406),(8,t119407)])
theorem t81672_ok : checkTreeNode 12 85 11 [1,2,0,5,7,0,8,9,0,6,4] [] [] t81672 = true := by
  dsimp only [t81672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119404_ok,t119405_ok,t119406_ok,t119407_ok]
  decide +kernel
def t81671 : CertTree := (.branch false t119400 [(2,t119401),(7,t119402),(8,t119403)])
theorem t81671_ok : checkTreeNode 12 85 11 [1,2,0,5,7,9,8,0,0,6,4] [] [] t81671 = true := by
  dsimp only [t81671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119400_ok,t119401_ok,t119402_ok,t119403_ok]
  decide +kernel
def t81670 : CertTree := (.branch false t119396 [(2,t119397),(6,t119398),(8,t119399)])
theorem t81670_ok : checkTreeNode 12 85 11 [1,2,0,5,7,8,0,9,0,6,4] [] [] t81670 = true := by
  dsimp only [t81670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119396_ok,t119397_ok,t119398_ok,t119399_ok]
  decide +kernel
def t81669 : CertTree := (.branch false t119392 [(2,t119393),(7,t119394),(8,t119395)])
theorem t81669_ok : checkTreeNode 12 85 11 [1,2,0,5,7,8,9,0,0,6,4] [] [] t81669 = true := by
  dsimp only [t81669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119392_ok,t119393_ok,t119394_ok,t119395_ok]
  decide +kernel
def t45863 : CertTree := (.advance 9 11 t81697)
theorem t45863_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,7,9,8,6,4] [] [] t45863 = true := by
  dsimp only [t45863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81697_ok]
  decide +kernel
def t45862 : CertTree := (.advance 9 11 t81696)
theorem t45862_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,7,0,8,6,4] [] [] t45862 = true := by
  dsimp only [t45862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81696_ok]
  decide +kernel
def t45861 : CertTree := (.conflictDup 3 5 8 10)
theorem t45861_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,7,0,8,6,4] [] [] t45861 = true := by
  decide +kernel
def t45860 : CertTree := (.conflictDup 2 4 8 10)
theorem t45860_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,7,0,8,6,4] [] [] t45860 = true := by
  decide +kernel
def t45859 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t45859_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,7,0,8,6,4] [9] [] t45859 = true := by
  decide +kernel
def t45858 : CertTree := (.conflictDup 6 8 8 10)
theorem t45858_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,7,8,9,6,4] [] [] t45858 = true := by
  decide +kernel
def t45857 : CertTree := (.advance 9 11 t81695)
theorem t45857_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,7,8,0,6,4] [] [] t45857 = true := by
  dsimp only [t45857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81695_ok]
  decide +kernel
def t45856 : CertTree := (.advance 9 11 t81694)
theorem t45856_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,7,8,0,6,4] [] [] t45856 = true := by
  dsimp only [t45856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81694_ok]
  decide +kernel
def t45855 : CertTree := (.dual 10000 [(64,p 0x5cb4a04a4e44f18a40c51852882942),(1019,p 0x172d281293913c62902946),(63,p 0x1725281293913c62902946),(128,p 0x5c94a089e2948),(382,p 0xb4a479a2948),(446,p 0x25291a314a),(382,p 0x1a294a)] [])
theorem t45855_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,7,8,0,6,4] [] [] t45855 = true := by
  decide +kernel
def t45854 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t45854_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,7,8,0,6,4] [9] [] t45854 = true := by
  decide +kernel
def t45853 : CertTree := (.conflictDup 5 7 8 10)
theorem t45853_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,7,0,9,6,4] [] [] t45853 = true := by
  decide +kernel
def t45852 : CertTree := (.advance 9 11 t81693)
theorem t45852_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,7,9,0,6,4] [] [] t45852 = true := by
  dsimp only [t45852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81693_ok]
  decide +kernel
def t45851 : CertTree := (.advance 9 11 t81692)
theorem t45851_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,7,0,0,6,4] [] [] t45851 = true := by
  dsimp only [t45851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81692_ok]
  decide +kernel
def t45850 : CertTree := (.dual 10003 [(93,p 0xbae4a0e2506223148),(1388,p 0xba6420e21061e3148),(834,p 0x2e9908388418394a),(278,p 0x264210)] [])
theorem t45850_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,7,0,0,6,4] [] [] t45850 = true := by
  decide +kernel
def t45849 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t45849_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,7,0,0,6,4] [9] [] t45849 = true := by
  decide +kernel
def t45848 : CertTree := (.advance 9 11 t81691)
theorem t45848_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,7,0,9,6,4] [] [] t45848 = true := by
  dsimp only [t45848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81691_ok]
  decide +kernel
def t45847 : CertTree := (.advance 9 11 t81690)
theorem t45847_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,7,9,0,6,4] [] [] t45847 = true := by
  dsimp only [t45847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81690_ok]
  decide +kernel
def t45846 : CertTree := (.advance 9 11 t81689)
theorem t45846_ok : checkTreeNode 12 85 10 [1,2,0,5,8,9,7,0,0,6,4] [] [] t45846 = true := by
  dsimp only [t45846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81689_ok]
  decide +kernel
def t45845 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t45845_ok : checkTreeNode 12 85 10 [1,2,9,5,8,0,7,0,0,6,4] [] [] t45845 = true := by
  decide +kernel
def t45844 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t45844_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,7,0,0,6,4] [9] [] t45844 = true := by
  decide +kernel
def t45843 : CertTree := (.advance 9 11 t81688)
theorem t45843_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,0,9,8,6,4] [] [] t45843 = true := by
  dsimp only [t45843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81688_ok]
  decide +kernel
def t45842 : CertTree := (.advance 9 11 t81687)
theorem t45842_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,9,0,8,6,4] [] [] t45842 = true := by
  dsimp only [t45842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81687_ok]
  decide +kernel
def t45841 : CertTree := (.conflictDup 3 5 8 10)
theorem t45841_ok : checkTreeNode 12 85 10 [1,2,0,5,9,7,0,0,8,6,4] [] [] t45841 = true := by
  decide +kernel
def t45840 : CertTree := (.conflictDup 2 4 8 10)
theorem t45840_ok : checkTreeNode 12 85 10 [1,2,9,5,0,7,0,0,8,6,4] [] [] t45840 = true := by
  decide +kernel
def t45839 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t45839_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,0,0,8,6,4] [9] [] t45839 = true := by
  decide +kernel
def t45838 : CertTree := (.advance 9 11 t81686)
theorem t45838_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,0,8,9,6,4] [] [] t45838 = true := by
  dsimp only [t45838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81686_ok]
  decide +kernel
def t45837 : CertTree := (.advance 9 11 t81685)
theorem t45837_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,9,8,0,6,4] [] [] t45837 = true := by
  dsimp only [t45837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81685_ok]
  decide +kernel
def t45836 : CertTree := (.advance 9 11 t81684)
theorem t45836_ok : checkTreeNode 12 85 10 [1,2,0,5,9,7,0,8,0,6,4] [] [] t45836 = true := by
  dsimp only [t45836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81684_ok]
  decide +kernel
def t45835 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t45835_ok : checkTreeNode 12 85 10 [1,2,9,5,0,7,0,8,0,6,4] [] [] t45835 = true := by
  decide +kernel
def t45834 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t45834_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,0,8,0,6,4] [9] [] t45834 = true := by
  decide +kernel
def t45833 : CertTree := (.conflictDup 5 7 8 10)
theorem t45833_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,8,0,9,6,4] [] [] t45833 = true := by
  decide +kernel
def t45832 : CertTree := (.advance 9 11 t81683)
theorem t45832_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,8,9,0,6,4] [] [] t45832 = true := by
  dsimp only [t45832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81683_ok]
  decide +kernel
def t45831 : CertTree := (.advance 9 11 t81682)
theorem t45831_ok : checkTreeNode 12 85 10 [1,2,0,5,9,7,8,0,0,6,4] [] [] t45831 = true := by
  dsimp only [t45831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81682_ok]
  decide +kernel
def t45830 : CertTree := (.dual 10003 [(93,p 0xbae4a0e2506223148),(1388,p 0xba6420e21061e3148),(834,p 0x2e9908388418394a),(278,p 0x264210)] [])
theorem t45830_ok : checkTreeNode 12 85 10 [1,2,9,5,0,7,8,0,0,6,4] [] [] t45830 = true := by
  decide +kernel
def t45829 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t45829_ok : checkTreeNode 12 85 10 [1,2,0,5,0,7,8,0,0,6,4] [9] [] t45829 = true := by
  decide +kernel
def t45828 : CertTree := (.conflictDup 4 6 8 10)
theorem t45828_ok : checkTreeNode 12 85 10 [1,2,0,5,8,7,0,0,9,6,4] [] [] t45828 = true := by
  decide +kernel
def t45827 : CertTree := (.advance 9 11 t81681)
theorem t45827_ok : checkTreeNode 12 85 10 [1,2,0,5,8,7,0,9,0,6,4] [] [] t45827 = true := by
  dsimp only [t45827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81681_ok]
  decide +kernel
def t45826 : CertTree := (.advance 9 11 t81680)
theorem t45826_ok : checkTreeNode 12 85 10 [1,2,0,5,8,7,9,0,0,6,4] [] [] t45826 = true := by
  dsimp only [t45826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81680_ok]
  decide +kernel
def t45825 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t45825_ok : checkTreeNode 12 85 10 [1,2,9,5,8,7,0,0,0,6,4] [] [] t45825 = true := by
  decide +kernel
def t45824 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t45824_ok : checkTreeNode 12 85 10 [1,2,0,5,8,7,0,0,0,6,4] [9] [] t45824 = true := by
  decide +kernel
def t45823 : CertTree := (.advance 9 11 t81679)
theorem t45823_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,0,9,8,6,4] [] [] t45823 = true := by
  dsimp only [t45823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81679_ok]
  decide +kernel
def t45822 : CertTree := (.advance 9 11 t81678)
theorem t45822_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,9,0,8,6,4] [] [] t45822 = true := by
  dsimp only [t45822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81678_ok]
  decide +kernel
def t45821 : CertTree := (.advance 9 11 t81677)
theorem t45821_ok : checkTreeNode 12 85 10 [1,2,0,5,7,9,0,0,8,6,4] [] [] t45821 = true := by
  dsimp only [t45821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81677_ok]
  decide +kernel
def t45820 : CertTree := (.conflictDup 2 4 8 10)
theorem t45820_ok : checkTreeNode 12 85 10 [1,2,9,5,7,0,0,0,8,6,4] [] [] t45820 = true := by
  decide +kernel
def t45819 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t45819_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,0,0,8,6,4] [9] [] t45819 = true := by
  decide +kernel
def t45818 : CertTree := (.advance 9 11 t81676)
theorem t45818_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,0,8,9,6,4] [] [] t45818 = true := by
  dsimp only [t45818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81676_ok]
  decide +kernel
def t45817 : CertTree := (.advance 9 11 t81675)
theorem t45817_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,9,8,0,6,4] [] [] t45817 = true := by
  dsimp only [t45817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81675_ok]
  decide +kernel
def t45816 : CertTree := (.advance 9 11 t81674)
theorem t45816_ok : checkTreeNode 12 85 10 [1,2,0,5,7,9,0,8,0,6,4] [] [] t45816 = true := by
  dsimp only [t45816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81674_ok]
  decide +kernel
def t45815 : CertTree := (.conflictDup 0 3 3 5)
theorem t45815_ok : checkTreeNode 12 85 10 [1,2,9,5,7,0,0,8,0,6,4] [] [] t45815 = true := by
  decide +kernel
def t45814 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t45814_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,0,8,0,6,4] [9] [] t45814 = true := by
  decide +kernel
def t45813 : CertTree := (.advance 9 11 t81673)
theorem t45813_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,8,0,9,6,4] [] [] t45813 = true := by
  dsimp only [t45813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81673_ok]
  decide +kernel
def t45812 : CertTree := (.advance 9 11 t81672)
theorem t45812_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,8,9,0,6,4] [] [] t45812 = true := by
  dsimp only [t45812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81672_ok]
  decide +kernel
def t45811 : CertTree := (.advance 9 11 t81671)
theorem t45811_ok : checkTreeNode 12 85 10 [1,2,0,5,7,9,8,0,0,6,4] [] [] t45811 = true := by
  dsimp only [t45811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81671_ok]
  decide +kernel
def t45810 : CertTree := (.conflictDup 0 3 3 5)
theorem t45810_ok : checkTreeNode 12 85 10 [1,2,9,5,7,0,8,0,0,6,4] [] [] t45810 = true := by
  decide +kernel
def t45809 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t45809_ok : checkTreeNode 12 85 10 [1,2,0,5,7,0,8,0,0,6,4] [9] [] t45809 = true := by
  decide +kernel
def t45808 : CertTree := (.conflictDup 4 6 8 10)
theorem t45808_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,0,0,9,6,4] [] [] t45808 = true := by
  decide +kernel
def t45807 : CertTree := (.advance 9 11 t81670)
theorem t45807_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,0,9,0,6,4] [] [] t45807 = true := by
  dsimp only [t45807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81670_ok]
  decide +kernel
def t45806 : CertTree := (.advance 9 11 t81669)
theorem t45806_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,9,0,0,6,4] [] [] t45806 = true := by
  dsimp only [t45806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81669_ok]
  decide +kernel
def t45805 : CertTree := (.conflictDup 0 3 3 5)
theorem t45805_ok : checkTreeNode 12 85 10 [1,2,9,5,7,8,0,0,0,6,4] [] [] t45805 = true := by
  decide +kernel
def t45804 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t45804_ok : checkTreeNode 12 85 10 [1,2,0,5,7,8,0,0,0,6,4] [9] [] t45804 = true := by
  decide +kernel
def t23330 : CertTree := (.branch false t45859 [(2,t45860),(4,t45861),(5,t45862),(7,t45863)])
theorem t23330_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,7,0,8,6,4] [] [] t23330 = true := by
  dsimp only [t23330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45859_ok,t45860_ok,t45861_ok,t45862_ok,t45863_ok]
  decide +kernel
def t23329 : CertTree := (.branch false t45854 [(2,t45855),(4,t45856),(5,t45857),(8,t45858)])
theorem t23329_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,7,8,0,6,4] [] [] t23329 = true := by
  dsimp only [t23329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45854_ok,t45855_ok,t45856_ok,t45857_ok,t45858_ok]
  decide +kernel
def t23328 : CertTree := (.branch false t45849 [(2,t45850),(4,t45851),(7,t45852),(8,t45853)])
theorem t23328_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,7,0,0,6,4] [] [] t23328 = true := by
  dsimp only [t23328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45849_ok,t45850_ok,t45851_ok,t45852_ok,t45853_ok]
  decide +kernel
def t23327 : CertTree := (.branch false t45844 [(2,t45845),(5,t45846),(7,t45847),(8,t45848)])
theorem t23327_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,7,0,0,6,4] [] [] t23327 = true := by
  dsimp only [t23327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45844_ok,t45845_ok,t45846_ok,t45847_ok,t45848_ok]
  decide +kernel
def t23326 : CertTree := (.conflictDup 1 3 9 11)
theorem t23326_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,7,0,0,6,4] [] [] t23326 = true := by
  decide +kernel
def t23325 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t23325_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,7,0,0,6,4] [8] [] t23325 = true := by
  decide +kernel
def t23324 : CertTree := (.branch false t45839 [(2,t45840),(4,t45841),(6,t45842),(7,t45843)])
theorem t23324_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,0,0,8,6,4] [] [] t23324 = true := by
  dsimp only [t23324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45839_ok,t45840_ok,t45841_ok,t45842_ok,t45843_ok]
  decide +kernel
def t23323 : CertTree := (.branch false t45834 [(2,t45835),(4,t45836),(6,t45837),(8,t45838)])
theorem t23323_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,0,8,0,6,4] [] [] t23323 = true := by
  dsimp only [t23323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45834_ok,t45835_ok,t45836_ok,t45837_ok,t45838_ok]
  decide +kernel
def t23322 : CertTree := (.branch false t45829 [(2,t45830),(4,t45831),(7,t45832),(8,t45833)])
theorem t23322_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,8,0,0,6,4] [] [] t23322 = true := by
  dsimp only [t23322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45829_ok,t45830_ok,t45831_ok,t45832_ok,t45833_ok]
  decide +kernel
def t23321 : CertTree := (.branch false t45824 [(2,t45825),(6,t45826),(7,t45827),(8,t45828)])
theorem t23321_ok : checkTreeNode 12 85 9 [1,2,0,5,8,7,0,0,0,6,4] [] [] t23321 = true := by
  dsimp only [t23321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45824_ok,t45825_ok,t45826_ok,t45827_ok,t45828_ok]
  decide +kernel
def t23320 : CertTree := (.conflictDup 1 3 9 11)
theorem t23320_ok : checkTreeNode 12 85 9 [1,2,8,5,0,7,0,0,0,6,4] [] [] t23320 = true := by
  decide +kernel
def t23319 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t23319_ok : checkTreeNode 12 85 9 [1,2,0,5,0,7,0,0,0,6,4] [8] [] t23319 = true := by
  decide +kernel
def t23318 : CertTree := (.branch false t45819 [(2,t45820),(5,t45821),(6,t45822),(7,t45823)])
theorem t23318_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,0,0,8,6,4] [] [] t23318 = true := by
  dsimp only [t23318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45819_ok,t45820_ok,t45821_ok,t45822_ok,t45823_ok]
  decide +kernel
def t23317 : CertTree := (.branch false t45814 [(2,t45815),(5,t45816),(6,t45817),(8,t45818)])
theorem t23317_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,0,8,0,6,4] [] [] t23317 = true := by
  dsimp only [t23317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45814_ok,t45815_ok,t45816_ok,t45817_ok,t45818_ok]
  decide +kernel
def t23316 : CertTree := (.branch false t45809 [(2,t45810),(5,t45811),(7,t45812),(8,t45813)])
theorem t23316_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,8,0,0,6,4] [] [] t23316 = true := by
  dsimp only [t23316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45809_ok,t45810_ok,t45811_ok,t45812_ok,t45813_ok]
  decide +kernel
def t23315 : CertTree := (.branch false t45804 [(2,t45805),(6,t45806),(7,t45807),(8,t45808)])
theorem t23315_ok : checkTreeNode 12 85 9 [1,2,0,5,7,8,0,0,0,6,4] [] [] t23315 = true := by
  dsimp only [t23315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45804_ok,t45805_ok,t45806_ok,t45807_ok,t45808_ok]
  decide +kernel
def t23314 : CertTree := (.conflictDup 1 3 9 11)
theorem t23314_ok : checkTreeNode 12 85 9 [1,2,8,5,7,0,0,0,0,6,4] [] [] t23314 = true := by
  decide +kernel
def t23313 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t23313_ok : checkTreeNode 12 85 9 [1,2,0,5,7,0,0,0,0,6,4] [8] [] t23313 = true := by
  decide +kernel
def t11250 : CertTree := (.branch false t23325 [(2,t23326),(4,t23327),(5,t23328),(7,t23329),(8,t23330)])
theorem t11250_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,7,0,0,6,4] [] [] t11250 = true := by
  dsimp only [t11250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23325_ok,t23326_ok,t23327_ok,t23328_ok,t23329_ok,t23330_ok]
  decide +kernel
def t11249 : CertTree := (.branch false t23319 [(2,t23320),(4,t23321),(6,t23322),(7,t23323),(8,t23324)])
theorem t11249_ok : checkTreeNode 12 85 8 [1,2,0,5,0,7,0,0,0,6,4] [] [] t11249 = true := by
  dsimp only [t11249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23319_ok,t23320_ok,t23321_ok,t23322_ok,t23323_ok,t23324_ok]
  decide +kernel
def t11248 : CertTree := (.branch false t23313 [(2,t23314),(5,t23315),(6,t23316),(7,t23317),(8,t23318)])
theorem t11248_ok : checkTreeNode 12 85 8 [1,2,0,5,7,0,0,0,0,6,4] [] [] t11248 = true := by
  dsimp only [t11248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23313_ok,t23314_ok,t23315_ok,t23316_ok,t23317_ok,t23318_ok]
  decide +kernel
def t11247 : CertTree := (.conflictDup 0 3 9 11)
theorem t11247_ok : checkTreeNode 12 85 8 [1,2,7,5,0,0,0,0,0,6,4] [] [] t11247 = true := by
  decide +kernel
def t11246 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t11246_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,0,0,6,4] [7] [] t11246 = true := by
  decide +kernel
def t11203 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t11203_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,6,7,4,5] [] [] t11203 = true := by
  decide +kernel
end Pure12L85
