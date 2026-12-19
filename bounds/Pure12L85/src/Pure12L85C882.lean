import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198973 : CertTree := (.conflictDup 4 7 7 11)
theorem t198973_ok : checkTreeNode 12 85 14 [2,1,0,6,11,10,8,13,7,5,4] [] [] t198973 = true := by
  decide +kernel
def t198972 : CertTree := (.conflictDup 0 3 8 11)
theorem t198972_ok : checkTreeNode 12 85 14 [2,1,13,6,11,10,8,0,7,5,4] [] [] t198972 = true := by
  decide +kernel
def t198971 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198971_ok : checkTreeNode 12 85 14 [2,1,0,6,11,10,8,0,7,5,4] [13] [] t198971 = true := by
  decide +kernel
def t198970 : CertTree := (.conflictDup 4 7 7 11)
theorem t198970_ok : checkTreeNode 12 85 14 [2,1,0,6,11,8,10,13,7,5,4] [] [] t198970 = true := by
  decide +kernel
def t198969 : CertTree := (.conflictDup 0 3 8 11)
theorem t198969_ok : checkTreeNode 12 85 14 [2,1,13,6,11,8,10,0,7,5,4] [] [] t198969 = true := by
  decide +kernel
def t198968 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198968_ok : checkTreeNode 12 85 14 [2,1,0,6,11,8,10,0,7,5,4] [13] [] t198968 = true := by
  decide +kernel
def t198967 : CertTree := (.conflictDup 4 6 6 8)
theorem t198967_ok : checkTreeNode 12 85 14 [2,1,0,6,8,13,11,10,7,5,4] [] [] t198967 = true := by
  decide +kernel
def t198966 : CertTree := (.conflictDup 0 3 8 11)
theorem t198966_ok : checkTreeNode 12 85 14 [2,1,13,6,8,0,11,10,7,5,4] [] [] t198966 = true := by
  decide +kernel
def t198965 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198965_ok : checkTreeNode 12 85 14 [2,1,0,6,8,0,11,10,7,5,4] [13] [] t198965 = true := by
  decide +kernel
def t198964 : CertTree := (.conflictDup 3 6 7 11)
theorem t198964_ok : checkTreeNode 12 85 14 [2,1,0,6,8,13,10,11,7,5,4] [] [] t198964 = true := by
  decide +kernel
def t198963 : CertTree := (.conflictDup 0 3 8 11)
theorem t198963_ok : checkTreeNode 12 85 14 [2,1,13,6,8,0,10,11,7,5,4] [] [] t198963 = true := by
  decide +kernel
def t198962 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198962_ok : checkTreeNode 12 85 14 [2,1,0,6,8,0,10,11,7,5,4] [13] [] t198962 = true := by
  decide +kernel
def t198961 : CertTree := (.conflictDup 4 7 7 11)
theorem t198961_ok : checkTreeNode 12 85 14 [2,1,0,6,8,11,10,13,7,5,4] [] [] t198961 = true := by
  decide +kernel
def t198960 : CertTree := (.conflictDup 0 3 8 11)
theorem t198960_ok : checkTreeNode 12 85 14 [2,1,13,6,8,11,10,0,7,5,4] [] [] t198960 = true := by
  decide +kernel
def t198959 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198959_ok : checkTreeNode 12 85 14 [2,1,0,6,8,11,10,0,7,5,4] [13] [] t198959 = true := by
  decide +kernel
def t198958 : CertTree := (.conflictDup 4 7 7 11)
theorem t198958_ok : checkTreeNode 12 85 14 [2,1,0,6,8,10,11,13,7,5,4] [] [] t198958 = true := by
  decide +kernel
def t198957 : CertTree := (.conflictDup 0 3 8 11)
theorem t198957_ok : checkTreeNode 12 85 14 [2,1,13,6,8,10,11,0,7,5,4] [] [] t198957 = true := by
  decide +kernel
def t198956 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198956_ok : checkTreeNode 12 85 14 [2,1,0,6,8,10,11,0,7,5,4] [13] [] t198956 = true := by
  decide +kernel
def t198955 : CertTree := (.conflictDup 1 4 8 11)
theorem t198955_ok : checkTreeNode 12 85 14 [2,1,13,6,8,10,7,12,11,5,4] [] [] t198955 = true := by
  decide +kernel
def t198954 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t198954_ok : checkTreeNode 12 85 14 [2,1,0,6,8,10,7,12,11,5,4] [13] [] t198954 = true := by
  decide +kernel
def t198953 : CertTree := (.conflictDup 1 4 8 11)
theorem t198953_ok : checkTreeNode 12 85 14 [2,1,13,6,8,7,10,12,11,5,4] [] [] t198953 = true := by
  decide +kernel
def t198952 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t198952_ok : checkTreeNode 12 85 14 [2,1,0,6,8,7,10,12,11,5,4] [13] [] t198952 = true := by
  decide +kernel
def t180705 : CertTree := (.branch false t198971 [(2,t198972),(7,t198973)])
theorem t180705_ok : checkTreeNode 12 85 13 [2,1,0,6,11,10,8,0,7,5,4] [] [] t180705 = true := by
  dsimp only [t180705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198971_ok,t198972_ok,t198973_ok]
  decide +kernel
def t180704 : CertTree := (.branch false t198968 [(2,t198969),(7,t198970)])
theorem t180704_ok : checkTreeNode 12 85 13 [2,1,0,6,11,8,10,0,7,5,4] [] [] t180704 = true := by
  dsimp only [t180704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198968_ok,t198969_ok,t198970_ok]
  decide +kernel
def t180703 : CertTree := (.branch false t198965 [(2,t198966),(5,t198967)])
theorem t180703_ok : checkTreeNode 12 85 13 [2,1,0,6,8,0,11,10,7,5,4] [] [] t180703 = true := by
  dsimp only [t180703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198965_ok,t198966_ok,t198967_ok]
  decide +kernel
def t180702 : CertTree := (.branch false t198962 [(2,t198963),(5,t198964)])
theorem t180702_ok : checkTreeNode 12 85 13 [2,1,0,6,8,0,10,11,7,5,4] [] [] t180702 = true := by
  dsimp only [t180702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198962_ok,t198963_ok,t198964_ok]
  decide +kernel
def t180701 : CertTree := (.branch false t198959 [(2,t198960),(7,t198961)])
theorem t180701_ok : checkTreeNode 12 85 13 [2,1,0,6,8,11,10,0,7,5,4] [] [] t180701 = true := by
  dsimp only [t180701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198959_ok,t198960_ok,t198961_ok]
  decide +kernel
def t180700 : CertTree := (.branch false t198956 [(2,t198957),(7,t198958)])
theorem t180700_ok : checkTreeNode 12 85 13 [2,1,0,6,8,10,11,0,7,5,4] [] [] t180700 = true := by
  dsimp only [t180700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198956_ok,t198957_ok,t198958_ok]
  decide +kernel
def t180699 : CertTree := (.conflictDup 4 6 8 11)
theorem t180699_ok : checkTreeNode 12 85 13 [2,1,0,6,11,10,8,7,12,5,4] [] [] t180699 = true := by
  decide +kernel
def t180698 : CertTree := (.conflictDup 0 3 6 8)
theorem t180698_ok : checkTreeNode 12 85 13 [2,1,12,6,11,10,8,7,0,5,4] [] [] t180698 = true := by
  decide +kernel
def t180697 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180697_ok : checkTreeNode 12 85 13 [2,1,0,6,11,10,8,7,0,5,4] [12] [] t180697 = true := by
  decide +kernel
def t180696 : CertTree := (.conflictDup 4 6 8 11)
theorem t180696_ok : checkTreeNode 12 85 13 [2,1,0,6,10,11,8,7,12,5,4] [] [] t180696 = true := by
  decide +kernel
def t180695 : CertTree := (.conflictDup 0 3 6 8)
theorem t180695_ok : checkTreeNode 12 85 13 [2,1,12,6,10,11,8,7,0,5,4] [] [] t180695 = true := by
  decide +kernel
def t180694 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180694_ok : checkTreeNode 12 85 13 [2,1,0,6,10,11,8,7,0,5,4] [12] [] t180694 = true := by
  decide +kernel
def t180693 : CertTree := (.conflictDup 3 6 7 11)
theorem t180693_ok : checkTreeNode 12 85 13 [2,1,0,6,8,12,11,7,10,5,4] [] [] t180693 = true := by
  decide +kernel
def t180692 : CertTree := (.conflictDup 1 4 8 11)
theorem t180692_ok : checkTreeNode 12 85 13 [2,1,12,6,8,0,11,7,10,5,4] [] [] t180692 = true := by
  decide +kernel
def t180691 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180691_ok : checkTreeNode 12 85 13 [2,1,0,6,8,0,11,7,10,5,4] [12] [] t180691 = true := by
  decide +kernel
def t180690 : CertTree := (.conflictDup 4 6 8 11)
theorem t180690_ok : checkTreeNode 12 85 13 [2,1,0,6,8,12,10,7,11,5,4] [] [] t180690 = true := by
  decide +kernel
def t180689 : CertTree := (.conflictDup 1 5 7 11)
theorem t180689_ok : checkTreeNode 12 85 13 [2,1,12,6,8,0,10,7,11,5,4] [] [] t180689 = true := by
  decide +kernel
def t180688 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180688_ok : checkTreeNode 12 85 13 [2,1,0,6,8,0,10,7,11,5,4] [12] [] t180688 = true := by
  decide +kernel
def t180687 : CertTree := (.conflictDup 5 7 8 11)
theorem t180687_ok : checkTreeNode 12 85 13 [2,1,0,6,8,11,10,7,12,5,4] [] [] t180687 = true := by
  decide +kernel
def t180686 : CertTree := (.conflictDup 0 4 5 7)
theorem t180686_ok : checkTreeNode 12 85 13 [2,1,12,6,8,11,10,7,0,5,4] [] [] t180686 = true := by
  decide +kernel
def t180685 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180685_ok : checkTreeNode 12 85 13 [2,1,0,6,8,11,10,7,0,5,4] [12] [] t180685 = true := by
  decide +kernel
def t180684 : CertTree := (.conflictDup 3 6 7 11)
theorem t180684_ok : checkTreeNode 12 85 13 [2,1,0,6,10,12,7,11,8,5,4] [] [] t180684 = true := by
  decide +kernel
def t180683 : CertTree := (.conflictDup 1 3 8 10)
theorem t180683_ok : checkTreeNode 12 85 13 [2,1,12,6,10,0,7,11,8,5,4] [] [] t180683 = true := by
  decide +kernel
def t180682 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180682_ok : checkTreeNode 12 85 13 [2,1,0,6,10,0,7,11,8,5,4] [12] [] t180682 = true := by
  decide +kernel
def t180681 : CertTree := (.conflictDup 3 6 6 9)
theorem t180681_ok : checkTreeNode 12 85 13 [2,1,0,6,10,11,7,12,8,5,4] [] [] t180681 = true := by
  decide +kernel
def t180680 : CertTree := (.conflictDup 1 3 8 10)
theorem t180680_ok : checkTreeNode 12 85 13 [2,1,12,6,10,11,7,0,8,5,4] [] [] t180680 = true := by
  decide +kernel
def t180679 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180679_ok : checkTreeNode 12 85 13 [2,1,0,6,10,11,7,0,8,5,4] [12] [] t180679 = true := by
  decide +kernel
def t180678 : CertTree := (.conflictDup 3 6 7 11)
theorem t180678_ok : checkTreeNode 12 85 13 [2,1,0,6,12,10,7,8,11,5,4] [] [] t180678 = true := by
  decide +kernel
def t180677 : CertTree := (.conflictDup 1 4 7 9)
theorem t180677_ok : checkTreeNode 12 85 13 [2,1,12,6,0,10,7,8,11,5,4] [] [] t180677 = true := by
  decide +kernel
def t180676 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180676_ok : checkTreeNode 12 85 13 [2,1,0,6,0,10,7,8,11,5,4] [12] [] t180676 = true := by
  decide +kernel
def t180675 : CertTree := (.conflictDup 4 6 8 11)
theorem t180675_ok : checkTreeNode 12 85 13 [2,1,0,6,10,11,7,8,12,5,4] [] [] t180675 = true := by
  decide +kernel
def t180674 : CertTree := (.conflictDup 0 3 6 8)
theorem t180674_ok : checkTreeNode 12 85 13 [2,1,12,6,10,11,7,8,0,5,4] [] [] t180674 = true := by
  decide +kernel
def t180673 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180673_ok : checkTreeNode 12 85 13 [2,1,0,6,10,11,7,8,0,5,4] [12] [] t180673 = true := by
  decide +kernel
def t180672 : CertTree := (.conflictDup 4 6 8 11)
theorem t180672_ok : checkTreeNode 12 85 13 [2,1,0,6,12,8,7,10,11,5,4] [] [] t180672 = true := by
  decide +kernel
def t180671 : CertTree := (.conflictDup 0 4 7 9)
theorem t180671_ok : checkTreeNode 12 85 13 [2,1,12,6,0,8,7,10,11,5,4] [] [] t180671 = true := by
  decide +kernel
def t180670 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180670_ok : checkTreeNode 12 85 13 [2,1,0,6,0,8,7,10,11,5,4] [12] [] t180670 = true := by
  decide +kernel
def t180669 : CertTree := (.conflictDup 5 7 8 11)
theorem t180669_ok : checkTreeNode 12 85 13 [2,1,0,6,8,12,7,11,10,5,4] [] [] t180669 = true := by
  decide +kernel
def t180668 : CertTree := (.conflictDup 1 4 8 11)
theorem t180668_ok : checkTreeNode 12 85 13 [2,1,12,6,8,0,7,11,10,5,4] [] [] t180668 = true := by
  decide +kernel
def t180667 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180667_ok : checkTreeNode 12 85 13 [2,1,0,6,8,0,7,11,10,5,4] [12] [] t180667 = true := by
  decide +kernel
def t180666 : CertTree := (.conflictDup 4 6 8 11)
theorem t180666_ok : checkTreeNode 12 85 13 [2,1,0,6,8,12,7,10,11,5,4] [] [] t180666 = true := by
  decide +kernel
def t180665 : CertTree := (.conflictDup 2 5 7 10)
theorem t180665_ok : checkTreeNode 12 85 13 [2,1,12,6,8,0,7,10,11,5,4] [] [] t180665 = true := by
  decide +kernel
def t180664 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180664_ok : checkTreeNode 12 85 13 [2,1,0,6,8,0,7,10,11,5,4] [12] [] t180664 = true := by
  decide +kernel
def t180663 : CertTree := (.conflictDup 6 8 8 10)
theorem t180663_ok : checkTreeNode 12 85 13 [2,1,0,6,8,11,7,10,12,5,4] [] [] t180663 = true := by
  decide +kernel
def t180662 : CertTree := (.conflictDup 2 4 5 7)
theorem t180662_ok : checkTreeNode 12 85 13 [2,1,12,6,8,11,7,10,0,5,4] [] [] t180662 = true := by
  decide +kernel
def t180661 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180661_ok : checkTreeNode 12 85 13 [2,1,0,6,8,11,7,10,0,5,4] [12] [] t180661 = true := by
  decide +kernel
def t180660 : CertTree := (.branch false t198954 [(2,t198955)])
theorem t180660_ok : checkTreeNode 12 85 13 [2,1,0,6,8,10,7,12,11,5,4] [] [] t180660 = true := by
  dsimp only [t180660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198954_ok,t198955_ok]
  decide +kernel
def t180659 : CertTree := (.conflictDup 2 4 4 6)
theorem t180659_ok : checkTreeNode 12 85 13 [2,1,12,6,8,10,7,0,11,5,4] [] [] t180659 = true := by
  decide +kernel
def t180658 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180658_ok : checkTreeNode 12 85 13 [2,1,0,6,8,10,7,0,11,5,4] [12] [] t180658 = true := by
  decide +kernel
def t180657 : CertTree := (.conflictDup 4 6 7 9)
theorem t180657_ok : checkTreeNode 12 85 13 [2,1,0,6,12,7,10,8,11,5,4] [] [] t180657 = true := by
  decide +kernel
def t180656 : CertTree := (.conflictDup 1 4 7 9)
theorem t180656_ok : checkTreeNode 12 85 13 [2,1,12,6,0,7,10,8,11,5,4] [] [] t180656 = true := by
  decide +kernel
def t180655 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180655_ok : checkTreeNode 12 85 13 [2,1,0,6,0,7,10,8,11,5,4] [12] [] t180655 = true := by
  decide +kernel
def t180654 : CertTree := (.conflictDup 4 6 8 10)
theorem t180654_ok : checkTreeNode 12 85 13 [2,1,0,6,10,7,11,8,12,5,4] [] [] t180654 = true := by
  decide +kernel
def t180653 : CertTree := (.conflictDup 1 4 6 8)
theorem t180653_ok : checkTreeNode 12 85 13 [2,1,12,6,10,7,11,8,0,5,4] [] [] t180653 = true := by
  decide +kernel
def t180652 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180652_ok : checkTreeNode 12 85 13 [2,1,0,6,10,7,11,8,0,5,4] [12] [] t180652 = true := by
  decide +kernel
def t180651 : CertTree := (.conflictDup 3 5 6 8)
theorem t180651_ok : checkTreeNode 12 85 13 [2,1,0,6,12,7,8,10,11,5,4] [] [] t180651 = true := by
  decide +kernel
def t180650 : CertTree := (.conflictDup 0 4 7 9)
theorem t180650_ok : checkTreeNode 12 85 13 [2,1,12,6,0,7,8,10,11,5,4] [] [] t180650 = true := by
  decide +kernel
def t180649 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180649_ok : checkTreeNode 12 85 13 [2,1,0,6,0,7,8,10,11,5,4] [12] [] t180649 = true := by
  decide +kernel
def t180648 : CertTree := (.conflictDup 4 6 8 10)
theorem t180648_ok : checkTreeNode 12 85 13 [2,1,0,6,10,7,8,11,12,5,4] [] [] t180648 = true := by
  decide +kernel
def t180647 : CertTree := (.conflictDup 1 4 6 8)
theorem t180647_ok : checkTreeNode 12 85 13 [2,1,12,6,10,7,8,11,0,5,4] [] [] t180647 = true := by
  decide +kernel
def t180646 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180646_ok : checkTreeNode 12 85 13 [2,1,0,6,10,7,8,11,0,5,4] [12] [] t180646 = true := by
  decide +kernel
def t180645 : CertTree := (.branch false t198952 [(2,t198953)])
theorem t180645_ok : checkTreeNode 12 85 13 [2,1,0,6,8,7,10,12,11,5,4] [] [] t180645 = true := by
  dsimp only [t180645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198952_ok,t198953_ok]
  decide +kernel
def t180644 : CertTree := (.conflictDup 0 3 4 6)
theorem t180644_ok : checkTreeNode 12 85 13 [2,1,12,6,8,7,10,0,11,5,4] [] [] t180644 = true := by
  decide +kernel
def t180643 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180643_ok : checkTreeNode 12 85 13 [2,1,0,6,8,7,10,0,11,5,4] [12] [] t180643 = true := by
  decide +kernel
def t149373 : CertTree := (.conflictDup 5 7 7 9)
theorem t149373_ok : checkTreeNode 12 85 12 [2,1,0,6,0,10,8,11,7,5,4] [] [] t149373 = true := by
  decide +kernel
def t149372 : CertTree := (.advance 8 10 t180705)
theorem t149372_ok : checkTreeNode 12 85 12 [2,1,0,6,11,10,8,0,7,5,4] [] [] t149372 = true := by
  dsimp only [t149372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180705_ok]
  decide +kernel
def t149371 : CertTree := (.conflictDup 1 3 8 10)
theorem t149371_ok : checkTreeNode 12 85 12 [2,1,11,6,0,10,8,0,7,5,4] [] [] t149371 = true := by
  decide +kernel
def t149370 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149370_ok : checkTreeNode 12 85 12 [2,1,0,6,0,10,8,0,7,5,4] [11] [] t149370 = true := by
  decide +kernel
def t149369 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t149369_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,11,10,7,5,4] [] [] t149369 = true := by
  decide +kernel
def t149368 : CertTree := (.conflictDup 3 5 7 9)
theorem t149368_ok : checkTreeNode 12 85 12 [2,1,0,6,11,8,0,10,7,5,4] [] [] t149368 = true := by
  decide +kernel
def t149367 : CertTree := (.conflictDup 1 3 8 10)
theorem t149367_ok : checkTreeNode 12 85 12 [2,1,11,6,0,8,0,10,7,5,4] [] [] t149367 = true := by
  decide +kernel
def t149366 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t149366_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,0,10,7,5,4] [11] [] t149366 = true := by
  decide +kernel
def t149365 : CertTree := (.conflictDup 5 7 7 9)
theorem t149365_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,10,11,7,5,4] [] [] t149365 = true := by
  decide +kernel
def t149364 : CertTree := (.advance 8 10 t180704)
theorem t149364_ok : checkTreeNode 12 85 12 [2,1,0,6,11,8,10,0,7,5,4] [] [] t149364 = true := by
  dsimp only [t149364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180704_ok]
  decide +kernel
def t149363 : CertTree := (.conflictDup 1 3 8 10)
theorem t149363_ok : checkTreeNode 12 85 12 [2,1,11,6,0,8,10,0,7,5,4] [] [] t149363 = true := by
  decide +kernel
def t149362 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149362_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,10,0,7,5,4] [11] [] t149362 = true := by
  decide +kernel
def t149361 : CertTree := (.advance 8 10 t180703)
theorem t149361_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,11,10,7,5,4] [] [] t149361 = true := by
  dsimp only [t149361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180703_ok]
  decide +kernel
def t149360 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t149360_ok : checkTreeNode 12 85 12 [2,1,0,6,8,11,0,10,7,5,4] [] [] t149360 = true := by
  decide +kernel
def t149359 : CertTree := (.conflictDup 1 3 8 10)
theorem t149359_ok : checkTreeNode 12 85 12 [2,1,11,6,8,0,0,10,7,5,4] [] [] t149359 = true := by
  decide +kernel
def t149358 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t149358_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,0,10,7,5,4] [11] [] t149358 = true := by
  decide +kernel
def t149357 : CertTree := (.advance 8 10 t180702)
theorem t149357_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,10,11,7,5,4] [] [] t149357 = true := by
  dsimp only [t149357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180702_ok]
  decide +kernel
def t149356 : CertTree := (.advance 8 10 t180701)
theorem t149356_ok : checkTreeNode 12 85 12 [2,1,0,6,8,11,10,0,7,5,4] [] [] t149356 = true := by
  dsimp only [t149356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180701_ok]
  decide +kernel
def t149355 : CertTree := (.conflictDup 1 3 8 10)
theorem t149355_ok : checkTreeNode 12 85 12 [2,1,11,6,8,0,10,0,7,5,4] [] [] t149355 = true := by
  decide +kernel
def t149354 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t149354_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,10,0,7,5,4] [11] [] t149354 = true := by
  decide +kernel
def t149353 : CertTree := (.conflictDup 4 6 7 9)
theorem t149353_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,0,11,7,5,4] [] [] t149353 = true := by
  decide +kernel
def t149352 : CertTree := (.advance 8 10 t180700)
theorem t149352_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,11,0,7,5,4] [] [] t149352 = true := by
  dsimp only [t149352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180700_ok]
  decide +kernel
def t149351 : CertTree := (.conflictDup 1 3 8 10)
theorem t149351_ok : checkTreeNode 12 85 12 [2,1,11,6,8,10,0,0,7,5,4] [] [] t149351 = true := by
  decide +kernel
def t149350 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t149350_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,0,0,7,5,4] [11] [] t149350 = true := by
  decide +kernel
def t149349 : CertTree := (.conflictDup 5 7 7 9)
theorem t149349_ok : checkTreeNode 12 85 12 [2,1,0,6,0,10,8,7,11,5,4] [] [] t149349 = true := by
  decide +kernel
def t149348 : CertTree := (.branch false t180697 [(2,t180698),(8,t180699)])
theorem t149348_ok : checkTreeNode 12 85 12 [2,1,0,6,11,10,8,7,0,5,4] [] [] t149348 = true := by
  dsimp only [t149348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180697_ok,t180698_ok,t180699_ok]
  decide +kernel
def t149347 : CertTree := (.conflictDup 1 4 5 7)
theorem t149347_ok : checkTreeNode 12 85 12 [2,1,11,6,0,10,8,7,0,5,4] [] [] t149347 = true := by
  decide +kernel
def t149346 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149346_ok : checkTreeNode 12 85 12 [2,1,0,6,0,10,8,7,0,5,4] [11] [] t149346 = true := by
  decide +kernel
def t149345 : CertTree := (.conflictDup 3 5 8 10)
theorem t149345_ok : checkTreeNode 12 85 12 [2,1,0,6,10,0,8,7,11,5,4] [] [] t149345 = true := by
  decide +kernel
def t149344 : CertTree := (.branch false t180694 [(2,t180695),(8,t180696)])
theorem t149344_ok : checkTreeNode 12 85 12 [2,1,0,6,10,11,8,7,0,5,4] [] [] t149344 = true := by
  dsimp only [t149344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180694_ok,t180695_ok,t180696_ok]
  decide +kernel
def t149343 : CertTree := (.dual 1 [(1,p 0x94a4318c)] [])
theorem t149343_ok : checkTreeNode 12 85 12 [2,1,11,6,10,0,8,7,0,5,4] [] [] t149343 = true := by
  decide +kernel
def t149342 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149342_ok : checkTreeNode 12 85 12 [2,1,0,6,10,0,8,7,0,5,4] [11] [] t149342 = true := by
  decide +kernel
def t149341 : CertTree := (.conflictDup 5 7 8 11)
theorem t149341_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,11,7,10,5,4] [] [] t149341 = true := by
  decide +kernel
def t149340 : CertTree := (.conflictDup 4 6 8 11)
theorem t149340_ok : checkTreeNode 12 85 12 [2,1,0,6,11,8,0,7,10,5,4] [] [] t149340 = true := by
  decide +kernel
def t149339 : CertTree := (.conflictDup 2 4 7 9)
theorem t149339_ok : checkTreeNode 12 85 12 [2,1,11,6,0,8,0,7,10,5,4] [] [] t149339 = true := by
  decide +kernel
def t149338 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t149338_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,0,7,10,5,4] [11] [] t149338 = true := by
  decide +kernel
def t149337 : CertTree := (.conflictDup 5 7 7 9)
theorem t149337_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,10,7,11,5,4] [] [] t149337 = true := by
  decide +kernel
def t149336 : CertTree := (.conflictDup 3 5 6 8)
theorem t149336_ok : checkTreeNode 12 85 12 [2,1,0,6,11,8,10,7,0,5,4] [] [] t149336 = true := by
  decide +kernel
def t149335 : CertTree := (.conflictDup 2 4 6 8)
theorem t149335_ok : checkTreeNode 12 85 12 [2,1,11,6,0,8,10,7,0,5,4] [] [] t149335 = true := by
  decide +kernel
def t149334 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149334_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,10,7,0,5,4] [11] [] t149334 = true := by
  decide +kernel
def t149333 : CertTree := (.conflictDup 3 5 8 10)
theorem t149333_ok : checkTreeNode 12 85 12 [2,1,0,6,10,8,0,7,11,5,4] [] [] t149333 = true := by
  decide +kernel
def t149332 : CertTree := (.conflictDup 4 6 6 8)
theorem t149332_ok : checkTreeNode 12 85 12 [2,1,0,6,10,8,11,7,0,5,4] [] [] t149332 = true := by
  decide +kernel
def t149331 : CertTree := (.conflictDup 1 4 4 6)
theorem t149331_ok : checkTreeNode 12 85 12 [2,1,11,6,10,8,0,7,0,5,4] [] [] t149331 = true := by
  decide +kernel
def t149330 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149330_ok : checkTreeNode 12 85 12 [2,1,0,6,10,8,0,7,0,5,4] [11] [] t149330 = true := by
  decide +kernel
def t149329 : CertTree := (.branch false t180691 [(2,t180692),(5,t180693)])
theorem t149329_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,11,7,10,5,4] [] [] t149329 = true := by
  dsimp only [t149329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180691_ok,t180692_ok,t180693_ok]
  decide +kernel
def t149328 : CertTree := (.conflictDup 4 6 8 11)
theorem t149328_ok : checkTreeNode 12 85 12 [2,1,0,6,8,11,0,7,10,5,4] [] [] t149328 = true := by
  decide +kernel
def t149327 : CertTree := (.conflictDup 1 5 7 11)
theorem t149327_ok : checkTreeNode 12 85 12 [2,1,11,6,8,0,0,7,10,5,4] [] [] t149327 = true := by
  decide +kernel
def t149326 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t149326_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,0,7,10,5,4] [11] [] t149326 = true := by
  decide +kernel
def t149325 : CertTree := (.branch false t180688 [(2,t180689),(5,t180690)])
theorem t149325_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,10,7,11,5,4] [] [] t149325 = true := by
  dsimp only [t149325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180688_ok,t180689_ok,t180690_ok]
  decide +kernel
def t149324 : CertTree := (.branch false t180685 [(2,t180686),(8,t180687)])
theorem t149324_ok : checkTreeNode 12 85 12 [2,1,0,6,8,11,10,7,0,5,4] [] [] t149324 = true := by
  dsimp only [t149324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180685_ok,t180686_ok,t180687_ok]
  decide +kernel
def t149323 : CertTree := (.conflictDup 2 4 6 8)
theorem t149323_ok : checkTreeNode 12 85 12 [2,1,11,6,8,0,10,7,0,5,4] [] [] t149323 = true := by
  decide +kernel
def t149322 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149322_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,10,7,0,5,4] [11] [] t149322 = true := by
  decide +kernel
def t149321 : CertTree := (.conflictDup 4 6 7 9)
theorem t149321_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,0,7,11,5,4] [] [] t149321 = true := by
  decide +kernel
def t149320 : CertTree := (.conflictDup 4 6 6 8)
theorem t149320_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,11,7,0,5,4] [] [] t149320 = true := by
  decide +kernel
def t149319 : CertTree := (.conflictDup 1 4 4 6)
theorem t149319_ok : checkTreeNode 12 85 12 [2,1,11,6,8,10,0,7,0,5,4] [] [] t149319 = true := by
  decide +kernel
def t149318 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149318_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,0,7,0,5,4] [11] [] t149318 = true := by
  decide +kernel
def t149317 : CertTree := (.branch false t180682 [(2,t180683),(5,t180684)])
theorem t149317_ok : checkTreeNode 12 85 12 [2,1,0,6,10,0,7,11,8,5,4] [] [] t149317 = true := by
  dsimp only [t149317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180682_ok,t180683_ok,t180684_ok]
  decide +kernel
def t149316 : CertTree := (.branch false t180679 [(2,t180680),(7,t180681)])
theorem t149316_ok : checkTreeNode 12 85 12 [2,1,0,6,10,11,7,0,8,5,4] [] [] t149316 = true := by
  dsimp only [t149316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180679_ok,t180680_ok,t180681_ok]
  decide +kernel
def t149315 : CertTree := (.conflictDup 2 4 8 11)
theorem t149315_ok : checkTreeNode 12 85 12 [2,1,11,6,10,0,7,0,8,5,4] [] [] t149315 = true := by
  decide +kernel
def t149314 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t149314_ok : checkTreeNode 12 85 12 [2,1,0,6,10,0,7,0,8,5,4] [11] [] t149314 = true := by
  decide +kernel
def t149313 : CertTree := (.branch false t180676 [(2,t180677),(4,t180678)])
theorem t149313_ok : checkTreeNode 12 85 12 [2,1,0,6,0,10,7,8,11,5,4] [] [] t149313 = true := by
  dsimp only [t149313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180676_ok,t180677_ok,t180678_ok]
  decide +kernel
def t149312 : CertTree := (.conflictDup 3 5 5 7)
theorem t149312_ok : checkTreeNode 12 85 12 [2,1,0,6,11,10,7,8,0,5,4] [] [] t149312 = true := by
  decide +kernel
def t149311 : CertTree := (.conflictDup 2 4 5 7)
theorem t149311_ok : checkTreeNode 12 85 12 [2,1,11,6,0,10,7,8,0,5,4] [] [] t149311 = true := by
  decide +kernel
def t149310 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149310_ok : checkTreeNode 12 85 12 [2,1,0,6,0,10,7,8,0,5,4] [11] [] t149310 = true := by
  decide +kernel
def t149309 : CertTree := (.conflictDup 3 5 8 10)
theorem t149309_ok : checkTreeNode 12 85 12 [2,1,0,6,10,0,7,8,11,5,4] [] [] t149309 = true := by
  decide +kernel
def t149308 : CertTree := (.branch false t180673 [(2,t180674),(8,t180675)])
theorem t149308_ok : checkTreeNode 12 85 12 [2,1,0,6,10,11,7,8,0,5,4] [] [] t149308 = true := by
  dsimp only [t149308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180673_ok,t180674_ok,t180675_ok]
  decide +kernel
def t149307 : CertTree := (.dual 1 [(1,p 0x94a4318c)] [])
theorem t149307_ok : checkTreeNode 12 85 12 [2,1,11,6,10,0,7,8,0,5,4] [] [] t149307 = true := by
  decide +kernel
def t149306 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149306_ok : checkTreeNode 12 85 12 [2,1,0,6,10,0,7,8,0,5,4] [11] [] t149306 = true := by
  decide +kernel
def t149305 : CertTree := (.branch false t180670 [(2,t180671),(4,t180672)])
theorem t149305_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,7,10,11,5,4] [] [] t149305 = true := by
  dsimp only [t149305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180670_ok,t180671_ok,t180672_ok]
  decide +kernel
def t149304 : CertTree := (.conflictDup 3 5 6 8)
theorem t149304_ok : checkTreeNode 12 85 12 [2,1,0,6,11,8,7,10,0,5,4] [] [] t149304 = true := by
  decide +kernel
def t149303 : CertTree := (.conflictDup 2 4 6 8)
theorem t149303_ok : checkTreeNode 12 85 12 [2,1,11,6,0,8,7,10,0,5,4] [] [] t149303 = true := by
  decide +kernel
def t149302 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149302_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,7,10,0,5,4] [11] [] t149302 = true := by
  decide +kernel
def t149301 : CertTree := (.conflictDup 3 5 8 10)
theorem t149301_ok : checkTreeNode 12 85 12 [2,1,0,6,10,8,7,0,11,5,4] [] [] t149301 = true := by
  decide +kernel
def t149300 : CertTree := (.conflictDup 4 6 6 8)
theorem t149300_ok : checkTreeNode 12 85 12 [2,1,0,6,10,8,7,11,0,5,4] [] [] t149300 = true := by
  decide +kernel
def t149299 : CertTree := (.conflictDup 1 4 4 6)
theorem t149299_ok : checkTreeNode 12 85 12 [2,1,11,6,10,8,7,0,0,5,4] [] [] t149299 = true := by
  decide +kernel
def t149298 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149298_ok : checkTreeNode 12 85 12 [2,1,0,6,10,8,7,0,0,5,4] [11] [] t149298 = true := by
  decide +kernel
def t149297 : CertTree := (.branch false t180667 [(2,t180668),(5,t180669)])
theorem t149297_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,7,11,10,5,4] [] [] t149297 = true := by
  dsimp only [t149297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180667_ok,t180668_ok,t180669_ok]
  decide +kernel
def t149296 : CertTree := (.conflictDup 4 6 8 11)
theorem t149296_ok : checkTreeNode 12 85 12 [2,1,0,6,8,11,7,0,10,5,4] [] [] t149296 = true := by
  decide +kernel
def t149295 : CertTree := (.conflictDup 0 3 3 5)
theorem t149295_ok : checkTreeNode 12 85 12 [2,1,11,6,8,0,7,0,10,5,4] [] [] t149295 = true := by
  decide +kernel
def t149294 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t149294_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,7,0,10,5,4] [11] [] t149294 = true := by
  decide +kernel
def t149293 : CertTree := (.branch false t180664 [(2,t180665),(5,t180666)])
theorem t149293_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,7,10,11,5,4] [] [] t149293 = true := by
  dsimp only [t149293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180664_ok,t180665_ok,t180666_ok]
  decide +kernel
def t149292 : CertTree := (.branch false t180661 [(2,t180662),(8,t180663)])
theorem t149292_ok : checkTreeNode 12 85 12 [2,1,0,6,8,11,7,10,0,5,4] [] [] t149292 = true := by
  dsimp only [t149292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180661_ok,t180662_ok,t180663_ok]
  decide +kernel
def t149291 : CertTree := (.conflictDup 2 4 6 8)
theorem t149291_ok : checkTreeNode 12 85 12 [2,1,11,6,8,0,7,10,0,5,4] [] [] t149291 = true := by
  decide +kernel
def t149290 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149290_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,7,10,0,5,4] [11] [] t149290 = true := by
  decide +kernel
def t149289 : CertTree := (.branch false t180658 [(2,t180659),(7,t180660)])
theorem t149289_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,7,0,11,5,4] [] [] t149289 = true := by
  dsimp only [t149289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180658_ok,t180659_ok,t180660_ok]
  decide +kernel
def t149288 : CertTree := (.conflictDup 4 6 6 8)
theorem t149288_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,7,11,0,5,4] [] [] t149288 = true := by
  decide +kernel
def t149287 : CertTree := (.conflictDup 2 4 5 7)
theorem t149287_ok : checkTreeNode 12 85 12 [2,1,11,6,8,10,7,0,0,5,4] [] [] t149287 = true := by
  decide +kernel
def t149286 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149286_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,7,0,0,5,4] [11] [] t149286 = true := by
  decide +kernel
def t149285 : CertTree := (.conflictDup 5 7 7 9)
theorem t149285_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,11,10,8,5,4] [] [] t149285 = true := by
  decide +kernel
def t149284 : CertTree := (.conflictDup 3 5 8 11)
theorem t149284_ok : checkTreeNode 12 85 12 [2,1,0,6,11,7,0,10,8,5,4] [] [] t149284 = true := by
  decide +kernel
def t149283 : CertTree := (.conflictDup 2 4 8 11)
theorem t149283_ok : checkTreeNode 12 85 12 [2,1,11,6,0,7,0,10,8,5,4] [] [] t149283 = true := by
  decide +kernel
def t149282 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t149282_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,0,10,8,5,4] [11] [] t149282 = true := by
  decide +kernel
def t149281 : CertTree := (.conflictDup 6 8 8 11)
theorem t149281_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,11,8,10,5,4] [] [] t149281 = true := by
  decide +kernel
def t149280 : CertTree := (.conflictDup 4 6 7 9)
theorem t149280_ok : checkTreeNode 12 85 12 [2,1,0,6,11,7,0,8,10,5,4] [] [] t149280 = true := by
  decide +kernel
def t149279 : CertTree := (.conflictDup 1 4 7 9)
theorem t149279_ok : checkTreeNode 12 85 12 [2,1,11,6,0,7,0,8,10,5,4] [] [] t149279 = true := by
  decide +kernel
def t149278 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t149278_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,0,8,10,5,4] [11] [] t149278 = true := by
  decide +kernel
def t149277 : CertTree := (.branch false t180655 [(2,t180656),(4,t180657)])
theorem t149277_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,10,8,11,5,4] [] [] t149277 = true := by
  dsimp only [t149277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180655_ok,t180656_ok,t180657_ok]
  decide +kernel
def t149276 : CertTree := (.conflictDup 4 6 6 8)
theorem t149276_ok : checkTreeNode 12 85 12 [2,1,0,6,11,7,10,8,0,5,4] [] [] t149276 = true := by
  decide +kernel
def t149275 : CertTree := (.conflictDup 1 4 6 8)
theorem t149275_ok : checkTreeNode 12 85 12 [2,1,11,6,0,7,10,8,0,5,4] [] [] t149275 = true := by
  decide +kernel
def t149274 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149274_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,10,8,0,5,4] [11] [] t149274 = true := by
  decide +kernel
def t149273 : CertTree := (.conflictDup 3 5 8 10)
theorem t149273_ok : checkTreeNode 12 85 12 [2,1,0,6,10,7,0,8,11,5,4] [] [] t149273 = true := by
  decide +kernel
def t149272 : CertTree := (.branch false t180652 [(2,t180653),(8,t180654)])
theorem t149272_ok : checkTreeNode 12 85 12 [2,1,0,6,10,7,11,8,0,5,4] [] [] t149272 = true := by
  dsimp only [t149272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180652_ok,t180653_ok,t180654_ok]
  decide +kernel
def t149271 : CertTree := (.conflictDup 2 4 4 6)
theorem t149271_ok : checkTreeNode 12 85 12 [2,1,11,6,10,7,0,8,0,5,4] [] [] t149271 = true := by
  decide +kernel
def t149270 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149270_ok : checkTreeNode 12 85 12 [2,1,0,6,10,7,0,8,0,5,4] [11] [] t149270 = true := by
  decide +kernel
def t149269 : CertTree := (.branch false t180649 [(2,t180650),(4,t180651)])
theorem t149269_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,8,10,11,5,4] [] [] t149269 = true := by
  dsimp only [t149269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180649_ok,t180650_ok,t180651_ok]
  decide +kernel
def t149268 : CertTree := (.conflictDup 4 6 6 8)
theorem t149268_ok : checkTreeNode 12 85 12 [2,1,0,6,11,7,8,10,0,5,4] [] [] t149268 = true := by
  decide +kernel
def t149267 : CertTree := (.conflictDup 1 4 6 8)
theorem t149267_ok : checkTreeNode 12 85 12 [2,1,11,6,0,7,8,10,0,5,4] [] [] t149267 = true := by
  decide +kernel
def t149266 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149266_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,8,10,0,5,4] [11] [] t149266 = true := by
  decide +kernel
def t149265 : CertTree := (.conflictDup 3 5 8 10)
theorem t149265_ok : checkTreeNode 12 85 12 [2,1,0,6,10,7,8,0,11,5,4] [] [] t149265 = true := by
  decide +kernel
def t149264 : CertTree := (.branch false t180646 [(2,t180647),(8,t180648)])
theorem t149264_ok : checkTreeNode 12 85 12 [2,1,0,6,10,7,8,11,0,5,4] [] [] t149264 = true := by
  dsimp only [t149264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180646_ok,t180647_ok,t180648_ok]
  decide +kernel
def t149263 : CertTree := (.conflictDup 2 4 4 6)
theorem t149263_ok : checkTreeNode 12 85 12 [2,1,11,6,10,7,8,0,0,5,4] [] [] t149263 = true := by
  decide +kernel
def t149262 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149262_ok : checkTreeNode 12 85 12 [2,1,0,6,10,7,8,0,0,5,4] [11] [] t149262 = true := by
  decide +kernel
def t149261 : CertTree := (.conflictDup 3 6 7 9)
theorem t149261_ok : checkTreeNode 12 85 12 [2,1,0,6,8,7,0,10,11,5,4] [] [] t149261 = true := by
  decide +kernel
def t149260 : CertTree := (.conflictDup 3 6 6 8)
theorem t149260_ok : checkTreeNode 12 85 12 [2,1,0,6,8,7,11,10,0,5,4] [] [] t149260 = true := by
  decide +kernel
def t149259 : CertTree := (.conflictDup 0 3 3 5)
theorem t149259_ok : checkTreeNode 12 85 12 [2,1,11,6,8,7,0,10,0,5,4] [] [] t149259 = true := by
  decide +kernel
def t149258 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149258_ok : checkTreeNode 12 85 12 [2,1,0,6,8,7,0,10,0,5,4] [11] [] t149258 = true := by
  decide +kernel
def t149257 : CertTree := (.branch false t180643 [(2,t180644),(7,t180645)])
theorem t149257_ok : checkTreeNode 12 85 12 [2,1,0,6,8,7,10,0,11,5,4] [] [] t149257 = true := by
  dsimp only [t149257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180643_ok,t180644_ok,t180645_ok]
  decide +kernel
def t149256 : CertTree := (.conflictDup 3 6 6 8)
theorem t149256_ok : checkTreeNode 12 85 12 [2,1,0,6,8,7,10,11,0,5,4] [] [] t149256 = true := by
  decide +kernel
def t149255 : CertTree := (.conflictDup 2 4 5 7)
theorem t149255_ok : checkTreeNode 12 85 12 [2,1,11,6,8,7,10,0,0,5,4] [] [] t149255 = true := by
  decide +kernel
def t149254 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t149254_ok : checkTreeNode 12 85 12 [2,1,0,6,8,7,10,0,0,5,4] [11] [] t149254 = true := by
  decide +kernel
def t110211 : CertTree := (.dual 10002 [(1667,p 0x79a294824418820c2),(5000,p 0x1a294a)] [])
theorem t110211_ok : checkTreeNode 12 85 11 [2,1,0,6,0,0,8,10,7,5,4] [] [] t110211 = true := by
  decide +kernel
def t110210 : CertTree := (.branch false t149370 [(2,t149371),(4,t149372),(7,t149373)])
theorem t110210_ok : checkTreeNode 12 85 11 [2,1,0,6,0,10,8,0,7,5,4] [] [] t110210 = true := by
  dsimp only [t110210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149370_ok,t149371_ok,t149372_ok,t149373_ok]
  decide +kernel
def t110209 : CertTree := (.conflictDup 3 5 8 11)
theorem t110209_ok : checkTreeNode 12 85 11 [2,1,0,6,10,0,8,0,7,5,4] [] [] t110209 = true := by
  decide +kernel
def t110208 : CertTree := (.conflictDup 2 4 8 11)
theorem t110208_ok : checkTreeNode 12 85 11 [2,1,10,6,0,0,8,0,7,5,4] [] [] t110208 = true := by
  decide +kernel
def t110207 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t110207_ok : checkTreeNode 12 85 11 [2,1,0,6,0,0,8,0,7,5,4] [10] [] t110207 = true := by
  decide +kernel
def t110206 : CertTree := (.branch false t149366 [(2,t149367),(4,t149368),(6,t149369)])
theorem t110206_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,0,10,7,5,4] [] [] t110206 = true := by
  dsimp only [t110206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149366_ok,t149367_ok,t149368_ok,t149369_ok]
  decide +kernel
def t110205 : CertTree := (.branch false t149362 [(2,t149363),(4,t149364),(7,t149365)])
theorem t110205_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,10,0,7,5,4] [] [] t110205 = true := by
  dsimp only [t110205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149362_ok,t149363_ok,t149364_ok,t149365_ok]
  decide +kernel
def t110204 : CertTree := (.conflictDup 3 5 8 11)
theorem t110204_ok : checkTreeNode 12 85 11 [2,1,0,6,10,8,0,0,7,5,4] [] [] t110204 = true := by
  decide +kernel
def t110203 : CertTree := (.conflictDup 2 4 8 11)
theorem t110203_ok : checkTreeNode 12 85 11 [2,1,10,6,0,8,0,0,7,5,4] [] [] t110203 = true := by
  decide +kernel
def t110202 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t110202_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,0,0,7,5,4] [10] [] t110202 = true := by
  decide +kernel
def t110201 : CertTree := (.branch false t149358 [(2,t149359),(5,t149360),(6,t149361)])
theorem t110201_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,0,10,7,5,4] [] [] t110201 = true := by
  dsimp only [t110201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149358_ok,t149359_ok,t149360_ok,t149361_ok]
  decide +kernel
def t110200 : CertTree := (.branch false t149354 [(2,t149355),(5,t149356),(7,t149357)])
theorem t110200_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,10,0,7,5,4] [] [] t110200 = true := by
  dsimp only [t110200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149354_ok,t149355_ok,t149356_ok,t149357_ok]
  decide +kernel
def t110199 : CertTree := (.branch false t149350 [(2,t149351),(6,t149352),(7,t149353)])
theorem t110199_ok : checkTreeNode 12 85 11 [2,1,0,6,8,10,0,0,7,5,4] [] [] t110199 = true := by
  dsimp only [t110199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149350_ok,t149351_ok,t149352_ok,t149353_ok]
  decide +kernel
def t110198 : CertTree := (.conflictDup 2 4 8 11)
theorem t110198_ok : checkTreeNode 12 85 11 [2,1,10,6,8,0,0,0,7,5,4] [] [] t110198 = true := by
  decide +kernel
def t110197 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t110197_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,0,0,7,5,4] [10] [] t110197 = true := by
  decide +kernel
def t110196 : CertTree := (.conflictDup 6 8 8 10)
theorem t110196_ok : checkTreeNode 12 85 11 [2,1,0,6,0,0,8,7,10,5,4] [] [] t110196 = true := by
  decide +kernel
def t110195 : CertTree := (.branch false t149346 [(2,t149347),(4,t149348),(8,t149349)])
theorem t110195_ok : checkTreeNode 12 85 11 [2,1,0,6,0,10,8,7,0,5,4] [] [] t110195 = true := by
  dsimp only [t110195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149346_ok,t149347_ok,t149348_ok,t149349_ok]
  decide +kernel
def t110194 : CertTree := (.branch false t149342 [(2,t149343),(5,t149344),(8,t149345)])
theorem t110194_ok : checkTreeNode 12 85 11 [2,1,0,6,10,0,8,7,0,5,4] [] [] t110194 = true := by
  dsimp only [t110194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149342_ok,t149343_ok,t149344_ok,t149345_ok]
  decide +kernel
def t110193 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t110193_ok : checkTreeNode 12 85 11 [2,1,10,6,0,0,8,7,0,5,4] [] [] t110193 = true := by
  decide +kernel
def t110192 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t110192_ok : checkTreeNode 12 85 11 [2,1,0,6,0,0,8,7,0,5,4] [10] [] t110192 = true := by
  decide +kernel
def t110191 : CertTree := (.branch false t149338 [(2,t149339),(4,t149340),(6,t149341)])
theorem t110191_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,0,7,10,5,4] [] [] t110191 = true := by
  dsimp only [t110191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149338_ok,t149339_ok,t149340_ok,t149341_ok]
  decide +kernel
def t110190 : CertTree := (.branch false t149334 [(2,t149335),(4,t149336),(8,t149337)])
theorem t110190_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,10,7,0,5,4] [] [] t110190 = true := by
  dsimp only [t110190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149334_ok,t149335_ok,t149336_ok,t149337_ok]
  decide +kernel
def t110189 : CertTree := (.branch false t149330 [(2,t149331),(6,t149332),(8,t149333)])
theorem t110189_ok : checkTreeNode 12 85 11 [2,1,0,6,10,8,0,7,0,5,4] [] [] t110189 = true := by
  dsimp only [t110189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149330_ok,t149331_ok,t149332_ok,t149333_ok]
  decide +kernel
def t110188 : CertTree := (.dual 3 [(1,p 0x1694911ce61a2948)] [])
theorem t110188_ok : checkTreeNode 12 85 11 [2,1,10,6,0,8,0,7,0,5,4] [] [] t110188 = true := by
  decide +kernel
def t110187 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110187_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,0,7,0,5,4] [10] [] t110187 = true := by
  decide +kernel
def t110186 : CertTree := (.branch false t149326 [(2,t149327),(5,t149328),(6,t149329)])
theorem t110186_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,0,7,10,5,4] [] [] t110186 = true := by
  dsimp only [t110186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149326_ok,t149327_ok,t149328_ok,t149329_ok]
  decide +kernel
def t110185 : CertTree := (.branch false t149322 [(2,t149323),(5,t149324),(8,t149325)])
theorem t110185_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,10,7,0,5,4] [] [] t110185 = true := by
  dsimp only [t110185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149322_ok,t149323_ok,t149324_ok,t149325_ok]
  decide +kernel
def t110184 : CertTree := (.branch false t149318 [(2,t149319),(6,t149320),(8,t149321)])
theorem t110184_ok : checkTreeNode 12 85 11 [2,1,0,6,8,10,0,7,0,5,4] [] [] t110184 = true := by
  dsimp only [t110184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149318_ok,t149319_ok,t149320_ok,t149321_ok]
  decide +kernel
def t110183 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t110183_ok : checkTreeNode 12 85 11 [2,1,10,6,8,0,0,7,0,5,4] [] [] t110183 = true := by
  decide +kernel
def t110182 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t110182_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,0,7,0,5,4] [10] [] t110182 = true := by
  decide +kernel
def t110181 : CertTree := (.conflictDup 6 8 8 11)
theorem t110181_ok : checkTreeNode 12 85 11 [2,1,0,6,0,0,7,10,8,5,4] [] [] t110181 = true := by
  decide +kernel
def t110180 : CertTree := (.conflictDup 5 7 8 11)
theorem t110180_ok : checkTreeNode 12 85 11 [2,1,0,6,0,10,7,0,8,5,4] [] [] t110180 = true := by
  decide +kernel
def t110179 : CertTree := (.branch false t149314 [(2,t149315),(5,t149316),(7,t149317)])
theorem t110179_ok : checkTreeNode 12 85 11 [2,1,0,6,10,0,7,0,8,5,4] [] [] t110179 = true := by
  dsimp only [t110179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149314_ok,t149315_ok,t149316_ok,t149317_ok]
  decide +kernel
def t110178 : CertTree := (.conflictDup 1 4 8 11)
theorem t110178_ok : checkTreeNode 12 85 11 [2,1,10,6,0,0,7,0,8,5,4] [] [] t110178 = true := by
  decide +kernel
def t110177 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t110177_ok : checkTreeNode 12 85 11 [2,1,0,6,0,0,7,0,8,5,4] [10] [] t110177 = true := by
  decide +kernel
def t110176 : CertTree := (.conflictDup 6 8 8 10)
theorem t110176_ok : checkTreeNode 12 85 11 [2,1,0,6,0,0,7,8,10,5,4] [] [] t110176 = true := by
  decide +kernel
def t110175 : CertTree := (.branch false t149310 [(2,t149311),(4,t149312),(8,t149313)])
theorem t110175_ok : checkTreeNode 12 85 11 [2,1,0,6,0,10,7,8,0,5,4] [] [] t110175 = true := by
  dsimp only [t110175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149310_ok,t149311_ok,t149312_ok,t149313_ok]
  decide +kernel
def t110174 : CertTree := (.branch false t149306 [(2,t149307),(5,t149308),(8,t149309)])
theorem t110174_ok : checkTreeNode 12 85 11 [2,1,0,6,10,0,7,8,0,5,4] [] [] t110174 = true := by
  dsimp only [t110174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149306_ok,t149307_ok,t149308_ok,t149309_ok]
  decide +kernel
def t110173 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t110173_ok : checkTreeNode 12 85 11 [2,1,10,6,0,0,7,8,0,5,4] [] [] t110173 = true := by
  decide +kernel
def t110172 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t110172_ok : checkTreeNode 12 85 11 [2,1,0,6,0,0,7,8,0,5,4] [10] [] t110172 = true := by
  decide +kernel
def t110171 : CertTree := (.conflictDup 5 7 8 10)
theorem t110171_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,7,0,10,5,4] [] [] t110171 = true := by
  decide +kernel
def t110170 : CertTree := (.branch false t149302 [(2,t149303),(4,t149304),(8,t149305)])
theorem t110170_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,7,10,0,5,4] [] [] t110170 = true := by
  dsimp only [t110170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149302_ok,t149303_ok,t149304_ok,t149305_ok]
  decide +kernel
def t110169 : CertTree := (.branch false t149298 [(2,t149299),(7,t149300),(8,t149301)])
theorem t110169_ok : checkTreeNode 12 85 11 [2,1,0,6,10,8,7,0,0,5,4] [] [] t110169 = true := by
  dsimp only [t110169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149298_ok,t149299_ok,t149300_ok,t149301_ok]
  decide +kernel
def t110168 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t110168_ok : checkTreeNode 12 85 11 [2,1,10,6,0,8,7,0,0,5,4] [] [] t110168 = true := by
  decide +kernel
def t110167 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110167_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,7,0,0,5,4] [10] [] t110167 = true := by
  decide +kernel
def t110166 : CertTree := (.branch false t149294 [(2,t149295),(5,t149296),(7,t149297)])
theorem t110166_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,7,0,10,5,4] [] [] t110166 = true := by
  dsimp only [t110166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149294_ok,t149295_ok,t149296_ok,t149297_ok]
  decide +kernel
def t110165 : CertTree := (.branch false t149290 [(2,t149291),(5,t149292),(8,t149293)])
theorem t110165_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,7,10,0,5,4] [] [] t110165 = true := by
  dsimp only [t110165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149290_ok,t149291_ok,t149292_ok,t149293_ok]
  decide +kernel
def t110164 : CertTree := (.branch false t149286 [(2,t149287),(7,t149288),(8,t149289)])
theorem t110164_ok : checkTreeNode 12 85 11 [2,1,0,6,8,10,7,0,0,5,4] [] [] t110164 = true := by
  dsimp only [t110164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149286_ok,t149287_ok,t149288_ok,t149289_ok]
  decide +kernel
def t110163 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t110163_ok : checkTreeNode 12 85 11 [2,1,10,6,8,0,7,0,0,5,4] [] [] t110163 = true := by
  decide +kernel
def t110162 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t110162_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,7,0,0,5,4] [10] [] t110162 = true := by
  decide +kernel
def t110161 : CertTree := (.branch false t149282 [(2,t149283),(4,t149284),(6,t149285)])
theorem t110161_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,0,10,8,5,4] [] [] t110161 = true := by
  dsimp only [t110161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149282_ok,t149283_ok,t149284_ok,t149285_ok]
  decide +kernel
def t110160 : CertTree := (.conflictDup 5 7 8 11)
theorem t110160_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,10,0,8,5,4] [] [] t110160 = true := by
  decide +kernel
def t110159 : CertTree := (.conflictDup 4 6 8 11)
theorem t110159_ok : checkTreeNode 12 85 11 [2,1,0,6,10,7,0,0,8,5,4] [] [] t110159 = true := by
  decide +kernel
def t110158 : CertTree := (.conflictDup 1 4 8 11)
theorem t110158_ok : checkTreeNode 12 85 11 [2,1,10,6,0,7,0,0,8,5,4] [] [] t110158 = true := by
  decide +kernel
def t110157 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t110157_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,0,0,8,5,4] [10] [] t110157 = true := by
  decide +kernel
def t110156 : CertTree := (.branch false t149278 [(2,t149279),(4,t149280),(6,t149281)])
theorem t110156_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,0,8,10,5,4] [] [] t110156 = true := by
  dsimp only [t110156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149278_ok,t149279_ok,t149280_ok,t149281_ok]
  decide +kernel
def t110155 : CertTree := (.branch false t149274 [(2,t149275),(4,t149276),(8,t149277)])
theorem t110155_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,10,8,0,5,4] [] [] t110155 = true := by
  dsimp only [t110155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149274_ok,t149275_ok,t149276_ok,t149277_ok]
  decide +kernel
def t110154 : CertTree := (.branch false t149270 [(2,t149271),(6,t149272),(8,t149273)])
theorem t110154_ok : checkTreeNode 12 85 11 [2,1,0,6,10,7,0,8,0,5,4] [] [] t110154 = true := by
  dsimp only [t110154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149270_ok,t149271_ok,t149272_ok,t149273_ok]
  decide +kernel
def t110153 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t110153_ok : checkTreeNode 12 85 11 [2,1,10,6,0,7,0,8,0,5,4] [] [] t110153 = true := by
  decide +kernel
def t110152 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110152_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,0,8,0,5,4] [10] [] t110152 = true := by
  decide +kernel
def t110151 : CertTree := (.conflictDup 5 7 8 10)
theorem t110151_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,8,0,10,5,4] [] [] t110151 = true := by
  decide +kernel
def t110150 : CertTree := (.branch false t149266 [(2,t149267),(4,t149268),(8,t149269)])
theorem t110150_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,8,10,0,5,4] [] [] t110150 = true := by
  dsimp only [t110150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149266_ok,t149267_ok,t149268_ok,t149269_ok]
  decide +kernel
def t110149 : CertTree := (.branch false t149262 [(2,t149263),(7,t149264),(8,t149265)])
theorem t110149_ok : checkTreeNode 12 85 11 [2,1,0,6,10,7,8,0,0,5,4] [] [] t110149 = true := by
  dsimp only [t110149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149262_ok,t149263_ok,t149264_ok,t149265_ok]
  decide +kernel
def t110148 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t110148_ok : checkTreeNode 12 85 11 [2,1,10,6,0,7,8,0,0,5,4] [] [] t110148 = true := by
  decide +kernel
def t110147 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110147_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,8,0,0,5,4] [10] [] t110147 = true := by
  decide +kernel
def t110146 : CertTree := (.conflictDup 4 6 8 10)
theorem t110146_ok : checkTreeNode 12 85 11 [2,1,0,6,8,7,0,0,10,5,4] [] [] t110146 = true := by
  decide +kernel
def t110145 : CertTree := (.branch false t149258 [(2,t149259),(6,t149260),(8,t149261)])
theorem t110145_ok : checkTreeNode 12 85 11 [2,1,0,6,8,7,0,10,0,5,4] [] [] t110145 = true := by
  dsimp only [t110145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149258_ok,t149259_ok,t149260_ok,t149261_ok]
  decide +kernel
def t110144 : CertTree := (.branch false t149254 [(2,t149255),(7,t149256),(8,t149257)])
theorem t110144_ok : checkTreeNode 12 85 11 [2,1,0,6,8,7,10,0,0,5,4] [] [] t110144 = true := by
  dsimp only [t110144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149254_ok,t149255_ok,t149256_ok,t149257_ok]
  decide +kernel
def t110143 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t110143_ok : checkTreeNode 12 85 11 [2,1,10,6,8,7,0,0,0,5,4] [] [] t110143 = true := by
  decide +kernel
def t110142 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t110142_ok : checkTreeNode 12 85 11 [2,1,0,6,8,7,0,0,0,5,4] [10] [] t110142 = true := by
  decide +kernel
def t72402 : CertTree := (.branch false t110207 [(2,t110208),(4,t110209),(5,t110210),(7,t110211)])
theorem t72402_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,8,0,7,5,4] [] [] t72402 = true := by
  dsimp only [t72402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110207_ok,t110208_ok,t110209_ok,t110210_ok,t110211_ok]
  decide +kernel
def t72401 : CertTree := (.branch false t110202 [(2,t110203),(4,t110204),(6,t110205),(7,t110206)])
theorem t72401_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,0,0,7,5,4] [] [] t72401 = true := by
  dsimp only [t72401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110202_ok,t110203_ok,t110204_ok,t110205_ok,t110206_ok]
  decide +kernel
def t72400 : CertTree := (.branch false t110197 [(2,t110198),(5,t110199),(6,t110200),(7,t110201)])
theorem t72400_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,0,0,7,5,4] [] [] t72400 = true := by
  dsimp only [t72400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110197_ok,t110198_ok,t110199_ok,t110200_ok,t110201_ok]
  decide +kernel
def t72399 : CertTree := (.branch false t110192 [(2,t110193),(4,t110194),(5,t110195),(8,t110196)])
theorem t72399_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,8,7,0,5,4] [] [] t72399 = true := by
  dsimp only [t72399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110192_ok,t110193_ok,t110194_ok,t110195_ok,t110196_ok]
  decide +kernel
def t72398 : CertTree := (.branch false t110187 [(2,t110188),(4,t110189),(6,t110190),(8,t110191)])
theorem t72398_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,0,7,0,5,4] [] [] t72398 = true := by
  dsimp only [t72398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110187_ok,t110188_ok,t110189_ok,t110190_ok,t110191_ok]
  decide +kernel
def t72397 : CertTree := (.branch false t110182 [(2,t110183),(5,t110184),(6,t110185),(8,t110186)])
theorem t72397_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,0,7,0,5,4] [] [] t72397 = true := by
  dsimp only [t72397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110182_ok,t110183_ok,t110184_ok,t110185_ok,t110186_ok]
  decide +kernel
def t72396 : CertTree := (.branch false t110177 [(2,t110178),(4,t110179),(5,t110180),(7,t110181)])
theorem t72396_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,7,0,8,5,4] [] [] t72396 = true := by
  dsimp only [t72396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110177_ok,t110178_ok,t110179_ok,t110180_ok,t110181_ok]
  decide +kernel
def t72395 : CertTree := (.branch false t110172 [(2,t110173),(4,t110174),(5,t110175),(8,t110176)])
theorem t72395_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,7,8,0,5,4] [] [] t72395 = true := by
  dsimp only [t72395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110172_ok,t110173_ok,t110174_ok,t110175_ok,t110176_ok]
  decide +kernel
def t72394 : CertTree := (.branch false t110167 [(2,t110168),(4,t110169),(7,t110170),(8,t110171)])
theorem t72394_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,7,0,0,5,4] [] [] t72394 = true := by
  dsimp only [t72394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110167_ok,t110168_ok,t110169_ok,t110170_ok,t110171_ok]
  decide +kernel
def t72393 : CertTree := (.branch false t110162 [(2,t110163),(5,t110164),(7,t110165),(8,t110166)])
theorem t72393_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,7,0,0,5,4] [] [] t72393 = true := by
  dsimp only [t72393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110162_ok,t110163_ok,t110164_ok,t110165_ok,t110166_ok]
  decide +kernel
def t72392 : CertTree := (.branch false t110157 [(2,t110158),(4,t110159),(6,t110160),(7,t110161)])
theorem t72392_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,0,0,8,5,4] [] [] t72392 = true := by
  dsimp only [t72392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110157_ok,t110158_ok,t110159_ok,t110160_ok,t110161_ok]
  decide +kernel
def t72391 : CertTree := (.branch false t110152 [(2,t110153),(4,t110154),(6,t110155),(8,t110156)])
theorem t72391_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,0,8,0,5,4] [] [] t72391 = true := by
  dsimp only [t72391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110152_ok,t110153_ok,t110154_ok,t110155_ok,t110156_ok]
  decide +kernel
def t72390 : CertTree := (.branch false t110147 [(2,t110148),(4,t110149),(7,t110150),(8,t110151)])
theorem t72390_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,8,0,0,5,4] [] [] t72390 = true := by
  dsimp only [t72390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110147_ok,t110148_ok,t110149_ok,t110150_ok,t110151_ok]
  decide +kernel
def t72389 : CertTree := (.branch false t110142 [(2,t110143),(6,t110144),(7,t110145),(8,t110146)])
theorem t72389_ok : checkTreeNode 12 85 10 [2,1,0,6,8,7,0,0,0,5,4] [] [] t72389 = true := by
  dsimp only [t72389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110142_ok,t110143_ok,t110144_ok,t110145_ok,t110146_ok]
  decide +kernel
def t38865 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t38865_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,8,7,5,4] [] [] t38865 = true := by
  decide +kernel
def t38864 : CertTree := (.advance 9 11 t72402)
theorem t38864_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,8,0,7,5,4] [] [] t38864 = true := by
  dsimp only [t38864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72402_ok]
  decide +kernel
def t38863 : CertTree := (.advance 9 11 t72401)
theorem t38863_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,0,0,7,5,4] [] [] t38863 = true := by
  dsimp only [t38863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72401_ok]
  decide +kernel
def t38862 : CertTree := (.advance 9 11 t72400)
theorem t38862_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,0,0,7,5,4] [] [] t38862 = true := by
  dsimp only [t38862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72400_ok]
  decide +kernel
def t38861 : CertTree := (.conflictDup 1 3 9 11)
theorem t38861_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,0,0,7,5,4] [] [] t38861 = true := by
  decide +kernel
def t38860 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t38860_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,0,7,5,4] [8] [] t38860 = true := by
  decide +kernel
def t38859 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t38859_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,7,8,5,4] [] [] t38859 = true := by
  decide +kernel
def t38858 : CertTree := (.advance 9 11 t72399)
theorem t38858_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,8,7,0,5,4] [] [] t38858 = true := by
  dsimp only [t38858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72399_ok]
  decide +kernel
def t38857 : CertTree := (.advance 9 11 t72398)
theorem t38857_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,0,7,0,5,4] [] [] t38857 = true := by
  dsimp only [t38857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72398_ok]
  decide +kernel
def t38856 : CertTree := (.advance 9 11 t72397)
theorem t38856_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,0,7,0,5,4] [] [] t38856 = true := by
  dsimp only [t38856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72397_ok]
  decide +kernel
def t38855 : CertTree := (.conflictDup 1 3 9 11)
theorem t38855_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,0,7,0,5,4] [] [] t38855 = true := by
  decide +kernel
def t38854 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t38854_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,7,0,5,4] [8] [] t38854 = true := by
  decide +kernel
def t38853 : CertTree := (.advance 9 11 t72396)
theorem t38853_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,7,0,8,5,4] [] [] t38853 = true := by
  dsimp only [t38853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72396_ok]
  decide +kernel
def t38852 : CertTree := (.advance 9 11 t72395)
theorem t38852_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,7,8,0,5,4] [] [] t38852 = true := by
  dsimp only [t38852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72395_ok]
  decide +kernel
def t38851 : CertTree := (.advance 9 11 t72394)
theorem t38851_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,7,0,0,5,4] [] [] t38851 = true := by
  dsimp only [t38851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72394_ok]
  decide +kernel
def t38850 : CertTree := (.advance 9 11 t72393)
theorem t38850_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,7,0,0,5,4] [] [] t38850 = true := by
  dsimp only [t38850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72393_ok]
  decide +kernel
def t38849 : CertTree := (.conflictDup 1 3 9 11)
theorem t38849_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,7,0,0,5,4] [] [] t38849 = true := by
  decide +kernel
def t38848 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t38848_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,7,0,0,5,4] [8] [] t38848 = true := by
  decide +kernel
def t38847 : CertTree := (.advance 9 11 t72392)
theorem t38847_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,0,0,8,5,4] [] [] t38847 = true := by
  dsimp only [t38847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72392_ok]
  decide +kernel
def t38846 : CertTree := (.advance 9 11 t72391)
theorem t38846_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,0,8,0,5,4] [] [] t38846 = true := by
  dsimp only [t38846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72391_ok]
  decide +kernel
def t38845 : CertTree := (.advance 9 11 t72390)
theorem t38845_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,8,0,0,5,4] [] [] t38845 = true := by
  dsimp only [t38845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72390_ok]
  decide +kernel
def t38844 : CertTree := (.advance 9 11 t72389)
theorem t38844_ok : checkTreeNode 12 85 9 [2,1,0,6,8,7,0,0,0,5,4] [] [] t38844 = true := by
  dsimp only [t38844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72389_ok]
  decide +kernel
def t38843 : CertTree := (.conflictDup 1 3 9 11)
theorem t38843_ok : checkTreeNode 12 85 9 [2,1,8,6,0,7,0,0,0,5,4] [] [] t38843 = true := by
  decide +kernel
def t38842 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t38842_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,0,0,0,5,4] [8] [] t38842 = true := by
  decide +kernel
def t19303 : CertTree := (.dual 1 [(1,p 0x4d13c63182108)] [])
theorem t19303_ok : checkTreeNode 12 85 8 [2,1,7,0,6,0,0,0,0,5,4] [] [] t19303 = true := by
  decide +kernel
def t19302 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t19302_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,0,0,5,4] [7] [] t19302 = true := by
  decide +kernel
def t19301 : CertTree := (.branch false t38860 [(2,t38861),(4,t38862),(5,t38863),(6,t38864),(7,t38865)])
theorem t19301_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,0,7,5,4] [] [] t19301 = true := by
  dsimp only [t19301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38860_ok,t38861_ok,t38862_ok,t38863_ok,t38864_ok,t38865_ok]
  decide +kernel
def t19300 : CertTree := (.branch false t38854 [(2,t38855),(4,t38856),(5,t38857),(6,t38858),(8,t38859)])
theorem t19300_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,7,0,5,4] [] [] t19300 = true := by
  dsimp only [t19300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38854_ok,t38855_ok,t38856_ok,t38857_ok,t38858_ok,t38859_ok]
  decide +kernel
def t19299 : CertTree := (.branch false t38848 [(2,t38849),(4,t38850),(5,t38851),(7,t38852),(8,t38853)])
theorem t19299_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,7,0,0,5,4] [] [] t19299 = true := by
  dsimp only [t19299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38848_ok,t38849_ok,t38850_ok,t38851_ok,t38852_ok,t38853_ok]
  decide +kernel
def t19298 : CertTree := (.branch false t38842 [(2,t38843),(4,t38844),(6,t38845),(7,t38846),(8,t38847)])
theorem t19298_ok : checkTreeNode 12 85 8 [2,1,0,6,0,7,0,0,0,5,4] [] [] t19298 = true := by
  dsimp only [t19298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38842_ok,t38843_ok,t38844_ok,t38845_ok,t38846_ok,t38847_ok]
  decide +kernel
end Pure12L85
