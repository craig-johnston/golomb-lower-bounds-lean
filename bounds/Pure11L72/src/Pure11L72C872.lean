import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224522 : CertTree := (.conflictDup 0 4 7 9)
theorem t224522_ok : checkTreeNode 11 72 15 [3,1,9,6,11,12,8,14,5,2] [] [] t224522 = true := by
  decide +kernel
def t224521 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224521_ok : checkTreeNode 11 72 15 [3,1,9,6,11,12,8,0,5,2] [14] [] t224521 = true := by
  decide +kernel
def t217008 : CertTree := (.conflictDup 2 5 6 9)
theorem t217008_ok : checkTreeNode 11 72 14 [3,1,11,10,6,8,9,13,5,2] [] [] t217008 = true := by
  decide +kernel
def t217007 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t217007_ok : checkTreeNode 11 72 14 [3,1,11,10,6,8,9,0,5,2] [13] [] t217007 = true := by
  decide +kernel
def t217006 : CertTree := (.conflictDup 0 3 7 9)
theorem t217006_ok : checkTreeNode 11 72 14 [3,1,13,9,6,8,10,12,5,2] [11] [] t217006 = true := by
  decide +kernel
def t217005 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217005_ok : checkTreeNode 11 72 14 [3,1,0,9,6,8,10,12,5,2] [13,11] [] t217005 = true := by
  decide +kernel
def t217004 : CertTree := (.conflictDup 1 5 6 10)
theorem t217004_ok : checkTreeNode 11 72 14 [3,1,13,8,6,9,10,11,5,2] [12] [] t217004 = true := by
  decide +kernel
def t217003 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217003_ok : checkTreeNode 11 72 14 [3,1,0,8,6,9,10,11,5,2] [13,12] [] t217003 = true := by
  decide +kernel
def t217002 : CertTree := (.branch false t224521 [(7,t224522)])
theorem t217002_ok : checkTreeNode 11 72 14 [3,1,9,6,11,12,8,0,5,2] [] [] t217002 = true := by
  dsimp only [t217002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224521_ok,t224522_ok]
  decide +kernel
def t217001 : CertTree := (.conflictDup 1 5 6 10)
theorem t217001_ok : checkTreeNode 11 72 14 [3,1,13,6,8,9,10,11,5,2] [12] [] t217001 = true := by
  decide +kernel
def t217000 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217000_ok : checkTreeNode 11 72 14 [3,1,0,6,8,9,10,11,5,2] [13,12] [] t217000 = true := by
  decide +kernel
def t201707 : CertTree := (.conflictDup 5 7 7 9)
theorem t201707_ok : checkTreeNode 11 72 13 [3,1,0,10,6,9,8,12,5,2] [11] [] t201707 = true := by
  decide +kernel
def t201706 : CertTree := (.conflictDup 1 4 4 7)
theorem t201706_ok : checkTreeNode 11 72 13 [3,1,12,10,6,9,8,0,5,2] [11] [] t201706 = true := by
  decide +kernel
def t201705 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201705_ok : checkTreeNode 11 72 13 [3,1,0,10,6,9,8,0,5,2] [12,11] [] t201705 = true := by
  decide +kernel
def t201704 : CertTree := (.conflictDup 5 7 7 9)
theorem t201704_ok : checkTreeNode 11 72 13 [3,1,10,0,6,9,8,12,5,2] [] [] t201704 = true := by
  decide +kernel
def t201703 : CertTree := (.conflictDup 1 4 4 7)
theorem t201703_ok : checkTreeNode 11 72 13 [3,1,10,12,6,9,8,0,5,2] [] [] t201703 = true := by
  decide +kernel
def t201702 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t201702_ok : checkTreeNode 11 72 13 [3,1,10,0,6,9,8,0,5,2] [12] [] t201702 = true := by
  decide +kernel
def t201701 : CertTree := (.conflictDup 3 6 6 9)
theorem t201701_ok : checkTreeNode 11 72 13 [3,1,0,9,6,10,8,12,5,2] [11] [] t201701 = true := by
  decide +kernel
def t201700 : CertTree := (.conflictDup 0 3 4 6)
theorem t201700_ok : checkTreeNode 11 72 13 [3,1,12,9,6,10,8,0,5,2] [11] [] t201700 = true := by
  decide +kernel
def t201699 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201699_ok : checkTreeNode 11 72 13 [3,1,0,9,6,10,8,0,5,2] [12,11] [] t201699 = true := by
  decide +kernel
def t201698 : CertTree := (.conflictDup 2 4 7 10)
theorem t201698_ok : checkTreeNode 11 72 13 [3,1,10,9,6,0,8,12,5,2] [] [] t201698 = true := by
  decide +kernel
def t201697 : CertTree := (.conflictDup 1 4 5 7)
theorem t201697_ok : checkTreeNode 11 72 13 [3,1,10,9,6,12,8,0,5,2] [] [] t201697 = true := by
  decide +kernel
def t201696 : CertTree := (.dual 4 [(1,p 0x1521071e398a)] [])
theorem t201696_ok : checkTreeNode 11 72 13 [3,1,10,9,6,0,8,0,5,2] [12] [] t201696 = true := by
  decide +kernel
def t201695 : CertTree := (.conflictDup 4 6 7 10)
theorem t201695_ok : checkTreeNode 11 72 13 [3,1,0,9,6,12,8,11,5,2] [10] [] t201695 = true := by
  decide +kernel
def t201694 : CertTree := (.conflictDup 0 3 7 9)
theorem t201694_ok : checkTreeNode 11 72 13 [3,1,12,9,6,0,8,11,5,2] [10] [] t201694 = true := by
  decide +kernel
def t201693 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201693_ok : checkTreeNode 11 72 13 [3,1,0,9,6,0,8,11,5,2] [12,10] [] t201693 = true := by
  decide +kernel
def t201692 : CertTree := (.conflictDup 5 7 7 10)
theorem t201692_ok : checkTreeNode 11 72 13 [3,1,0,9,6,11,8,12,5,2] [10] [] t201692 = true := by
  decide +kernel
def t201691 : CertTree := (.conflictDup 0 4 4 7)
theorem t201691_ok : checkTreeNode 11 72 13 [3,1,12,9,6,11,8,0,5,2] [10] [] t201691 = true := by
  decide +kernel
def t201690 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201690_ok : checkTreeNode 11 72 13 [3,1,0,9,6,11,8,0,5,2] [12,10] [] t201690 = true := by
  decide +kernel
def t201689 : CertTree := (.conflictDup 4 6 7 10)
theorem t201689_ok : checkTreeNode 11 72 13 [3,1,9,0,6,12,8,11,5,2] [] [] t201689 = true := by
  decide +kernel
def t201688 : CertTree := (.conflictDup 3 5 7 10)
theorem t201688_ok : checkTreeNode 11 72 13 [3,1,9,12,6,0,8,11,5,2] [] [] t201688 = true := by
  decide +kernel
def t201687 : CertTree := (.dual 2 [(2,p 0x318c)] [])
theorem t201687_ok : checkTreeNode 11 72 13 [3,1,9,0,6,0,8,11,5,2] [12] [] t201687 = true := by
  decide +kernel
def t201686 : CertTree := (.conflictDup 5 7 7 10)
theorem t201686_ok : checkTreeNode 11 72 13 [3,1,9,0,6,11,8,12,5,2] [] [] t201686 = true := by
  decide +kernel
def t201685 : CertTree := (.conflictDup 0 4 4 7)
theorem t201685_ok : checkTreeNode 11 72 13 [3,1,9,12,6,11,8,0,5,2] [] [] t201685 = true := by
  decide +kernel
def t201684 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t201684_ok : checkTreeNode 11 72 13 [3,1,9,0,6,11,8,0,5,2] [12] [] t201684 = true := by
  decide +kernel
def t201683 : CertTree := (.conflictDup 3 5 7 9)
theorem t201683_ok : checkTreeNode 11 72 13 [3,1,9,11,6,0,8,12,5,2] [] [] t201683 = true := by
  decide +kernel
def t201682 : CertTree := (.conflictDup 2 4 5 7)
theorem t201682_ok : checkTreeNode 11 72 13 [3,1,9,11,6,12,8,0,5,2] [] [] t201682 = true := by
  decide +kernel
def t201681 : CertTree := (.dual 2 [(2,p 0x318c)] [])
theorem t201681_ok : checkTreeNode 11 72 13 [3,1,9,11,6,0,8,0,5,2] [12] [] t201681 = true := by
  decide +kernel
def t201680 : CertTree := (.branch false t217007 [(7,t217008)])
theorem t201680_ok : checkTreeNode 11 72 13 [3,1,11,10,6,8,9,0,5,2] [] [] t201680 = true := by
  dsimp only [t201680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217007_ok,t217008_ok]
  decide +kernel
def t201679 : CertTree := (.conflictDup 5 7 7 9)
theorem t201679_ok : checkTreeNode 11 72 13 [3,1,0,10,6,8,9,12,5,2] [11] [] t201679 = true := by
  decide +kernel
def t201678 : CertTree := (.conflictDup 1 4 4 7)
theorem t201678_ok : checkTreeNode 11 72 13 [3,1,12,10,6,8,9,0,5,2] [11] [] t201678 = true := by
  decide +kernel
def t201677 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201677_ok : checkTreeNode 11 72 13 [3,1,0,10,6,8,9,0,5,2] [12,11] [] t201677 = true := by
  decide +kernel
def t201676 : CertTree := (.branch false t217005 [(2,t217006)])
theorem t201676_ok : checkTreeNode 11 72 13 [3,1,0,9,6,8,10,12,5,2] [11] [] t201676 = true := by
  dsimp only [t201676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217005_ok,t217006_ok]
  decide +kernel
def t201675 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t201675_ok : checkTreeNode 11 72 13 [3,1,12,9,6,8,10,0,5,2] [11] [] t201675 = true := by
  decide +kernel
def t201674 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201674_ok : checkTreeNode 11 72 13 [3,1,0,9,6,8,10,0,5,2] [12,11] [] t201674 = true := by
  decide +kernel
def t201673 : CertTree := (.conflictDup 3 6 6 10)
theorem t201673_ok : checkTreeNode 11 72 13 [3,1,0,8,6,12,9,10,5,2] [11] [] t201673 = true := by
  decide +kernel
def t201672 : CertTree := (.conflictDup 2 5 6 10)
theorem t201672_ok : checkTreeNode 11 72 13 [3,1,12,8,6,0,9,10,5,2] [11] [] t201672 = true := by
  decide +kernel
def t201671 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201671_ok : checkTreeNode 11 72 13 [3,1,0,8,6,0,9,10,5,2] [12,11] [] t201671 = true := by
  decide +kernel
def t201670 : CertTree := (.conflictDup 5 7 7 10)
theorem t201670_ok : checkTreeNode 11 72 13 [3,1,0,8,6,10,9,12,5,2] [11] [] t201670 = true := by
  decide +kernel
def t201669 : CertTree := (.conflictDup 0 3 4 6)
theorem t201669_ok : checkTreeNode 11 72 13 [3,1,12,8,6,10,9,0,5,2] [11] [] t201669 = true := by
  decide +kernel
def t201668 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201668_ok : checkTreeNode 11 72 13 [3,1,0,8,6,10,9,0,5,2] [12,11] [] t201668 = true := by
  decide +kernel
def t201667 : CertTree := (.conflictDup 4 6 7 10)
theorem t201667_ok : checkTreeNode 11 72 13 [3,1,0,8,6,12,9,11,5,2] [10] [] t201667 = true := by
  decide +kernel
def t201666 : CertTree := (.conflictDup 0 3 7 9)
theorem t201666_ok : checkTreeNode 11 72 13 [3,1,12,8,6,0,9,11,5,2] [10] [] t201666 = true := by
  decide +kernel
def t201665 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201665_ok : checkTreeNode 11 72 13 [3,1,0,8,6,0,9,11,5,2] [12,10] [] t201665 = true := by
  decide +kernel
def t201664 : CertTree := (.conflictDup 4 6 7 9)
theorem t201664_ok : checkTreeNode 11 72 13 [3,1,0,8,6,11,9,12,5,2] [10] [] t201664 = true := by
  decide +kernel
def t201663 : CertTree := (.conflictDup 2 4 5 7)
theorem t201663_ok : checkTreeNode 11 72 13 [3,1,12,8,6,11,9,0,5,2] [10] [] t201663 = true := by
  decide +kernel
def t201662 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201662_ok : checkTreeNode 11 72 13 [3,1,0,8,6,11,9,0,5,2] [12,10] [] t201662 = true := by
  decide +kernel
def t201661 : CertTree := (.conflictDup 0 3 7 9)
theorem t201661_ok : checkTreeNode 11 72 13 [3,1,12,8,6,9,10,11,5,2] [] [] t201661 = true := by
  decide +kernel
def t201660 : CertTree := (.branch false t217003 [(2,t217004)])
theorem t201660_ok : checkTreeNode 11 72 13 [3,1,0,8,6,9,10,11,5,2] [12] [] t201660 = true := by
  dsimp only [t201660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217003_ok,t217004_ok]
  decide +kernel
def t201659 : CertTree := (.conflictDup 5 7 7 10)
theorem t201659_ok : checkTreeNode 11 72 13 [3,1,0,8,6,9,10,12,5,2] [11] [] t201659 = true := by
  decide +kernel
def t201658 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t201658_ok : checkTreeNode 11 72 13 [3,1,12,8,6,9,10,0,5,2] [11] [] t201658 = true := by
  decide +kernel
def t201657 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201657_ok : checkTreeNode 11 72 13 [3,1,0,8,6,9,10,0,5,2] [12,11] [] t201657 = true := by
  decide +kernel
def t201656 : CertTree := (.conflictDup 3 6 6 8)
theorem t201656_ok : checkTreeNode 11 72 13 [3,1,0,8,6,9,11,12,5,2] [10] [] t201656 = true := by
  decide +kernel
def t201655 : CertTree := (.conflictDup 2 4 5 7)
theorem t201655_ok : checkTreeNode 11 72 13 [3,1,12,8,6,9,11,0,5,2] [10] [] t201655 = true := by
  decide +kernel
def t201654 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201654_ok : checkTreeNode 11 72 13 [3,1,0,8,6,9,11,0,5,2] [12,10] [] t201654 = true := by
  decide +kernel
def t201653 : CertTree := (.conflictDup 1 3 7 9)
theorem t201653_ok : checkTreeNode 11 72 13 [3,1,12,6,10,11,9,8,5,2] [] [] t201653 = true := by
  decide +kernel
def t201652 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t201652_ok : checkTreeNode 11 72 13 [3,1,0,6,10,11,9,8,5,2] [12] [] t201652 = true := by
  decide +kernel
def t201651 : CertTree := (.conflictDup 1 3 7 9)
theorem t201651_ok : checkTreeNode 11 72 13 [3,1,12,6,11,9,10,8,5,2] [] [] t201651 = true := by
  decide +kernel
def t201650 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t201650_ok : checkTreeNode 11 72 13 [3,1,0,6,11,9,10,8,5,2] [12] [] t201650 = true := by
  decide +kernel
def t201649 : CertTree := (.conflictDup 4 6 7 10)
theorem t201649_ok : checkTreeNode 11 72 13 [3,1,0,6,10,9,8,12,5,2] [11] [] t201649 = true := by
  decide +kernel
def t201648 : CertTree := (.conflictDup 1 4 4 6)
theorem t201648_ok : checkTreeNode 11 72 13 [3,1,12,6,10,9,8,0,5,2] [11] [] t201648 = true := by
  decide +kernel
def t201647 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201647_ok : checkTreeNode 11 72 13 [3,1,0,6,10,9,8,0,5,2] [12,11] [] t201647 = true := by
  decide +kernel
def t201646 : CertTree := (.conflictDup 4 6 7 10)
theorem t201646_ok : checkTreeNode 11 72 13 [3,1,0,6,9,10,8,12,5,2] [11] [] t201646 = true := by
  decide +kernel
def t201645 : CertTree := (.conflictDup 2 4 5 7)
theorem t201645_ok : checkTreeNode 11 72 13 [3,1,12,6,9,10,8,0,5,2] [11] [] t201645 = true := by
  decide +kernel
def t201644 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201644_ok : checkTreeNode 11 72 13 [3,1,0,6,9,10,8,0,5,2] [12,11] [] t201644 = true := by
  decide +kernel
def t201643 : CertTree := (.conflictDup 1 4 7 9)
theorem t201643_ok : checkTreeNode 11 72 13 [3,1,10,6,9,0,8,12,5,2] [] [] t201643 = true := by
  decide +kernel
def t201642 : CertTree := (.conflictDup 0 4 5 7)
theorem t201642_ok : checkTreeNode 11 72 13 [3,1,10,6,9,12,8,0,5,2] [] [] t201642 = true := by
  decide +kernel
def t201641 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t201641_ok : checkTreeNode 11 72 13 [3,1,10,6,9,0,8,0,5,2] [12] [] t201641 = true := by
  decide +kernel
def t201640 : CertTree := (.conflictDup 5 7 7 10)
theorem t201640_ok : checkTreeNode 11 72 13 [3,1,0,6,9,11,8,12,5,2] [10] [] t201640 = true := by
  decide +kernel
def t201639 : CertTree := (.conflictDup 1 4 5 7)
theorem t201639_ok : checkTreeNode 11 72 13 [3,1,12,6,9,11,8,0,5,2] [10] [] t201639 = true := by
  decide +kernel
def t201638 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201638_ok : checkTreeNode 11 72 13 [3,1,0,6,9,11,8,0,5,2] [12,10] [] t201638 = true := by
  decide +kernel
def t201637 : CertTree := (.conflictDup 0 4 7 10)
theorem t201637_ok : checkTreeNode 11 72 13 [3,1,9,6,11,0,8,12,5,2] [] [] t201637 = true := by
  decide +kernel
def t201636 : CertTree := (.advance 0 3 t217002)
theorem t201636_ok : checkTreeNode 11 72 13 [3,1,9,6,11,12,8,0,5,2] [] [] t201636 = true := by
  dsimp only [t201636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217002_ok]
  decide +kernel
def t201635 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t201635_ok : checkTreeNode 11 72 13 [3,1,9,6,11,0,8,0,5,2] [12] [] t201635 = true := by
  decide +kernel
def t201634 : CertTree := (.conflictDup 5 7 7 9)
theorem t201634_ok : checkTreeNode 11 72 13 [3,1,0,6,10,8,9,12,5,2] [11] [] t201634 = true := by
  decide +kernel
def t201633 : CertTree := (.conflictDup 2 4 4 6)
theorem t201633_ok : checkTreeNode 11 72 13 [3,1,12,6,10,8,9,0,5,2] [11] [] t201633 = true := by
  decide +kernel
def t201632 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201632_ok : checkTreeNode 11 72 13 [3,1,0,6,10,8,9,0,5,2] [12,11] [] t201632 = true := by
  decide +kernel
def t201631 : CertTree := (.conflictDup 4 6 7 9)
theorem t201631_ok : checkTreeNode 11 72 13 [3,1,0,6,9,8,10,12,5,2] [11] [] t201631 = true := by
  decide +kernel
def t201630 : CertTree := (.conflictDup 2 4 5 7)
theorem t201630_ok : checkTreeNode 11 72 13 [3,1,12,6,9,8,10,0,5,2] [11] [] t201630 = true := by
  decide +kernel
def t201629 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201629_ok : checkTreeNode 11 72 13 [3,1,0,6,9,8,10,0,5,2] [12,11] [] t201629 = true := by
  decide +kernel
def t201628 : CertTree := (.conflictDup 3 6 6 10)
theorem t201628_ok : checkTreeNode 11 72 13 [3,1,0,6,8,12,9,10,5,2] [11] [] t201628 = true := by
  decide +kernel
def t201627 : CertTree := (.conflictDup 2 5 6 10)
theorem t201627_ok : checkTreeNode 11 72 13 [3,1,12,6,8,0,9,10,5,2] [11] [] t201627 = true := by
  decide +kernel
def t201626 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201626_ok : checkTreeNode 11 72 13 [3,1,0,6,8,0,9,10,5,2] [12,11] [] t201626 = true := by
  decide +kernel
def t201625 : CertTree := (.conflictDup 5 7 7 10)
theorem t201625_ok : checkTreeNode 11 72 13 [3,1,0,6,8,10,9,12,5,2] [11] [] t201625 = true := by
  decide +kernel
def t201624 : CertTree := (.conflictDup 1 4 5 7)
theorem t201624_ok : checkTreeNode 11 72 13 [3,1,12,6,8,10,9,0,5,2] [11] [] t201624 = true := by
  decide +kernel
def t201623 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201623_ok : checkTreeNode 11 72 13 [3,1,0,6,8,10,9,0,5,2] [12,11] [] t201623 = true := by
  decide +kernel
def t201622 : CertTree := (.conflictDup 2 4 7 10)
theorem t201622_ok : checkTreeNode 11 72 13 [3,1,12,6,8,9,10,11,5,2] [] [] t201622 = true := by
  decide +kernel
def t201621 : CertTree := (.branch false t217000 [(2,t217001)])
theorem t201621_ok : checkTreeNode 11 72 13 [3,1,0,6,8,9,10,11,5,2] [12] [] t201621 = true := by
  dsimp only [t201621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217000_ok,t217001_ok]
  decide +kernel
def t201620 : CertTree := (.conflictDup 5 7 7 10)
theorem t201620_ok : checkTreeNode 11 72 13 [3,1,0,6,8,9,10,12,5,2] [11] [] t201620 = true := by
  decide +kernel
def t201619 : CertTree := (.conflictDup 1 4 5 7)
theorem t201619_ok : checkTreeNode 11 72 13 [3,1,12,6,8,9,10,0,5,2] [11] [] t201619 = true := by
  decide +kernel
def t201618 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201618_ok : checkTreeNode 11 72 13 [3,1,0,6,8,9,10,0,5,2] [12,11] [] t201618 = true := by
  decide +kernel
def t175190 : CertTree := (.conflictDup 3 5 6 8)
theorem t175190_ok : checkTreeNode 11 72 12 [3,1,0,11,6,10,9,8,5,2] [] [] t175190 = true := by
  decide +kernel
def t175189 : CertTree := (.conflictDup 0 3 7 10)
theorem t175189_ok : checkTreeNode 11 72 12 [3,1,11,0,6,10,9,8,5,2] [] [] t175189 = true := by
  decide +kernel
def t175188 : CertTree := (.dual 2 [(1,p 0x48e18c4),(1,p 0x2108)] [])
theorem t175188_ok : checkTreeNode 11 72 12 [3,1,0,0,6,10,9,8,5,2] [11] [] t175188 = true := by
  decide +kernel
def t175187 : CertTree := (.conflictDup 4 6 6 8)
theorem t175187_ok : checkTreeNode 11 72 12 [3,1,0,10,6,11,9,8,5,2] [] [] t175187 = true := by
  decide +kernel
def t175186 : CertTree := (.conflictDup 0 3 7 10)
theorem t175186_ok : checkTreeNode 11 72 12 [3,1,11,10,6,0,9,8,5,2] [] [] t175186 = true := by
  decide +kernel
def t175185 : CertTree := (.dual 9999 [(3333,p 0x318c1c318818c2),(3334,p 0x318c)] [])
theorem t175185_ok : checkTreeNode 11 72 12 [3,1,0,10,6,0,9,8,5,2] [11] [] t175185 = true := by
  decide +kernel
def t175184 : CertTree := (.conflictDup 3 5 7 9)
theorem t175184_ok : checkTreeNode 11 72 12 [3,1,0,10,6,9,8,11,5,2] [] [] t175184 = true := by
  decide +kernel
def t175183 : CertTree := (.conflictDup 0 3 4 6)
theorem t175183_ok : checkTreeNode 11 72 12 [3,1,11,10,6,9,8,0,5,2] [] [] t175183 = true := by
  decide +kernel
def t175182 : CertTree := (.branch false t201705 [(2,t201706),(7,t201707)])
theorem t175182_ok : checkTreeNode 11 72 12 [3,1,0,10,6,9,8,0,5,2] [11] [] t175182 = true := by
  dsimp only [t175182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201705_ok,t201706_ok,t201707_ok]
  decide +kernel
def t175181 : CertTree := (.branch false t201702 [(3,t201703),(7,t201704)])
theorem t175181_ok : checkTreeNode 11 72 12 [3,1,10,0,6,9,8,0,5,2] [] [] t175181 = true := by
  dsimp only [t175181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201702_ok,t201703_ok,t201704_ok]
  decide +kernel
def t175180 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t175180_ok : checkTreeNode 11 72 12 [3,1,0,0,6,9,8,11,5,2] [10] [] t175180 = true := by
  decide +kernel
def t175179 : CertTree := (.conflictDup 3 5 5 7)
theorem t175179_ok : checkTreeNode 11 72 12 [3,1,0,11,6,9,8,0,5,2] [10] [] t175179 = true := by
  decide +kernel
def t175178 : CertTree := (.conflictDup 0 3 4 6)
theorem t175178_ok : checkTreeNode 11 72 12 [3,1,11,0,6,9,8,0,5,2] [10] [] t175178 = true := by
  decide +kernel
def t175177 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t175177_ok : checkTreeNode 11 72 12 [3,1,0,0,6,9,8,0,5,2] [11,10] [] t175177 = true := by
  decide +kernel
def t175176 : CertTree := (.conflictDup 5 7 7 10)
theorem t175176_ok : checkTreeNode 11 72 12 [3,1,0,9,6,10,8,11,5,2] [] [] t175176 = true := by
  decide +kernel
def t175175 : CertTree := (.conflictDup 0 4 4 7)
theorem t175175_ok : checkTreeNode 11 72 12 [3,1,11,9,6,10,8,0,5,2] [] [] t175175 = true := by
  decide +kernel
def t175174 : CertTree := (.branch false t201699 [(2,t201700),(7,t201701)])
theorem t175174_ok : checkTreeNode 11 72 12 [3,1,0,9,6,10,8,0,5,2] [11] [] t175174 = true := by
  dsimp only [t175174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201699_ok,t201700_ok,t201701_ok]
  decide +kernel
def t175173 : CertTree := (.branch false t201696 [(5,t201697),(7,t201698)])
theorem t175173_ok : checkTreeNode 11 72 12 [3,1,10,9,6,0,8,0,5,2] [] [] t175173 = true := by
  dsimp only [t175173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201696_ok,t201697_ok,t201698_ok]
  decide +kernel
def t175172 : CertTree := (.branch false t201693 [(2,t201694),(5,t201695)])
theorem t175172_ok : checkTreeNode 11 72 12 [3,1,0,9,6,0,8,11,5,2] [10] [] t175172 = true := by
  dsimp only [t175172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201693_ok,t201694_ok,t201695_ok]
  decide +kernel
def t175171 : CertTree := (.branch false t201690 [(2,t201691),(7,t201692)])
theorem t175171_ok : checkTreeNode 11 72 12 [3,1,0,9,6,11,8,0,5,2] [10] [] t175171 = true := by
  dsimp only [t175171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201690_ok,t201691_ok,t201692_ok]
  decide +kernel
def t175170 : CertTree := (.conflictDup 0 3 3 5)
theorem t175170_ok : checkTreeNode 11 72 12 [3,1,11,9,6,0,8,0,5,2] [10] [] t175170 = true := by
  decide +kernel
def t175169 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t175169_ok : checkTreeNode 11 72 12 [3,1,0,9,6,0,8,0,5,2] [11,10] [] t175169 = true := by
  decide +kernel
def t175168 : CertTree := (.branch false t201687 [(3,t201688),(5,t201689)])
theorem t175168_ok : checkTreeNode 11 72 12 [3,1,9,0,6,0,8,11,5,2] [] [] t175168 = true := by
  dsimp only [t175168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201687_ok,t201688_ok,t201689_ok]
  decide +kernel
def t175167 : CertTree := (.branch false t201684 [(3,t201685),(7,t201686)])
theorem t175167_ok : checkTreeNode 11 72 12 [3,1,9,0,6,11,8,0,5,2] [] [] t175167 = true := by
  dsimp only [t175167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201684_ok,t201685_ok,t201686_ok]
  decide +kernel
def t175166 : CertTree := (.branch false t201681 [(5,t201682),(7,t201683)])
theorem t175166_ok : checkTreeNode 11 72 12 [3,1,9,11,6,0,8,0,5,2] [] [] t175166 = true := by
  dsimp only [t175166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201681_ok,t201682_ok,t201683_ok]
  decide +kernel
def t175165 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t175165_ok : checkTreeNode 11 72 12 [3,1,9,0,6,0,8,0,5,2] [11] [] t175165 = true := by
  decide +kernel
def t175164 : CertTree := (.conflictDup 3 5 7 9)
theorem t175164_ok : checkTreeNode 11 72 12 [3,1,0,10,6,8,9,11,5,2] [] [] t175164 = true := by
  decide +kernel
def t175163 : CertTree := (.advance 1 3 t201680)
theorem t175163_ok : checkTreeNode 11 72 12 [3,1,11,10,6,8,9,0,5,2] [] [] t175163 = true := by
  dsimp only [t175163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201680_ok]
  decide +kernel
def t175162 : CertTree := (.branch false t201677 [(2,t201678),(7,t201679)])
theorem t175162_ok : checkTreeNode 11 72 12 [3,1,0,10,6,8,9,0,5,2] [11] [] t175162 = true := by
  dsimp only [t175162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201677_ok,t201678_ok,t201679_ok]
  decide +kernel
def t175161 : CertTree := (.conflictDup 5 7 7 10)
theorem t175161_ok : checkTreeNode 11 72 12 [3,1,0,9,6,8,10,11,5,2] [] [] t175161 = true := by
  decide +kernel
def t175160 : CertTree := (.conflictDup 0 4 4 7)
theorem t175160_ok : checkTreeNode 11 72 12 [3,1,11,9,6,8,10,0,5,2] [] [] t175160 = true := by
  decide +kernel
def t175159 : CertTree := (.branch false t201674 [(2,t201675),(7,t201676)])
theorem t175159_ok : checkTreeNode 11 72 12 [3,1,0,9,6,8,10,0,5,2] [11] [] t175159 = true := by
  dsimp only [t175159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201674_ok,t201675_ok,t201676_ok]
  decide +kernel
def t175158 : CertTree := (.conflictDup 4 6 7 10)
theorem t175158_ok : checkTreeNode 11 72 12 [3,1,0,8,6,11,9,10,5,2] [] [] t175158 = true := by
  decide +kernel
def t175157 : CertTree := (.conflictDup 0 3 7 9)
theorem t175157_ok : checkTreeNode 11 72 12 [3,1,11,8,6,0,9,10,5,2] [] [] t175157 = true := by
  decide +kernel
def t175156 : CertTree := (.branch false t201671 [(2,t201672),(5,t201673)])
theorem t175156_ok : checkTreeNode 11 72 12 [3,1,0,8,6,0,9,10,5,2] [11] [] t175156 = true := by
  dsimp only [t175156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201671_ok,t201672_ok,t201673_ok]
  decide +kernel
def t175155 : CertTree := (.conflictDup 4 6 7 9)
theorem t175155_ok : checkTreeNode 11 72 12 [3,1,0,8,6,10,9,11,5,2] [] [] t175155 = true := by
  decide +kernel
def t175154 : CertTree := (.conflictDup 2 4 5 7)
theorem t175154_ok : checkTreeNode 11 72 12 [3,1,11,8,6,10,9,0,5,2] [] [] t175154 = true := by
  decide +kernel
def t175153 : CertTree := (.branch false t201668 [(2,t201669),(7,t201670)])
theorem t175153_ok : checkTreeNode 11 72 12 [3,1,0,8,6,10,9,0,5,2] [11] [] t175153 = true := by
  dsimp only [t175153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201668_ok,t201669_ok,t201670_ok]
  decide +kernel
def t175152 : CertTree := (.branch false t201665 [(2,t201666),(5,t201667)])
theorem t175152_ok : checkTreeNode 11 72 12 [3,1,0,8,6,0,9,11,5,2] [10] [] t175152 = true := by
  dsimp only [t175152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201665_ok,t201666_ok,t201667_ok]
  decide +kernel
def t175151 : CertTree := (.branch false t201662 [(2,t201663),(7,t201664)])
theorem t175151_ok : checkTreeNode 11 72 12 [3,1,0,8,6,11,9,0,5,2] [10] [] t175151 = true := by
  dsimp only [t175151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201662_ok,t201663_ok,t201664_ok]
  decide +kernel
def t175150 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t175150_ok : checkTreeNode 11 72 12 [3,1,11,8,6,0,9,0,5,2] [10] [] t175150 = true := by
  decide +kernel
def t175149 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t175149_ok : checkTreeNode 11 72 12 [3,1,0,8,6,0,9,0,5,2] [11,10] [] t175149 = true := by
  decide +kernel
def t175148 : CertTree := (.branch false t201660 [(2,t201661)])
theorem t175148_ok : checkTreeNode 11 72 12 [3,1,0,8,6,9,10,11,5,2] [] [] t175148 = true := by
  dsimp only [t175148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201660_ok,t201661_ok]
  decide +kernel
def t175147 : CertTree := (.conflictDup 2 4 5 7)
theorem t175147_ok : checkTreeNode 11 72 12 [3,1,11,8,6,9,10,0,5,2] [] [] t175147 = true := by
  decide +kernel
def t175146 : CertTree := (.branch false t201657 [(2,t201658),(7,t201659)])
theorem t175146_ok : checkTreeNode 11 72 12 [3,1,0,8,6,9,10,0,5,2] [11] [] t175146 = true := by
  dsimp only [t175146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201657_ok,t201658_ok,t201659_ok]
  decide +kernel
def t175145 : CertTree := (.dual 3 [(1,p 0x1e39cc1c318818c2)] [])
theorem t175145_ok : checkTreeNode 11 72 12 [3,1,0,8,6,9,0,11,5,2] [10] [] t175145 = true := by
  decide +kernel
def t175144 : CertTree := (.branch false t201654 [(2,t201655),(7,t201656)])
theorem t175144_ok : checkTreeNode 11 72 12 [3,1,0,8,6,9,11,0,5,2] [10] [] t175144 = true := by
  dsimp only [t175144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201654_ok,t201655_ok,t201656_ok]
  decide +kernel
def t175143 : CertTree := (.conflictDup 0 3 4 6)
theorem t175143_ok : checkTreeNode 11 72 12 [3,1,11,8,6,9,0,0,5,2] [10] [] t175143 = true := by
  decide +kernel
def t175142 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t175142_ok : checkTreeNode 11 72 12 [3,1,0,8,6,9,0,0,5,2] [11,10] [] t175142 = true := by
  decide +kernel
def t175141 : CertTree := (.conflictDup 3 5 6 8)
theorem t175141_ok : checkTreeNode 11 72 12 [3,1,0,6,11,10,9,8,5,2] [] [] t175141 = true := by
  decide +kernel
def t175140 : CertTree := (.conflictDup 0 3 7 10)
theorem t175140_ok : checkTreeNode 11 72 12 [3,1,11,6,0,10,9,8,5,2] [] [] t175140 = true := by
  decide +kernel
def t175139 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t175139_ok : checkTreeNode 11 72 12 [3,1,0,6,0,10,9,8,5,2] [11] [] t175139 = true := by
  decide +kernel
def t175138 : CertTree := (.branch false t201652 [(2,t201653)])
theorem t175138_ok : checkTreeNode 11 72 12 [3,1,0,6,10,11,9,8,5,2] [] [] t175138 = true := by
  dsimp only [t175138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201652_ok,t201653_ok]
  decide +kernel
def t175137 : CertTree := (.conflictDup 0 3 7 10)
theorem t175137_ok : checkTreeNode 11 72 12 [3,1,11,6,10,0,9,8,5,2] [] [] t175137 = true := by
  decide +kernel
def t175136 : CertTree := (.dual 9999 [(3333,p 0x318c1c318818c2),(3334,p 0x318c)] [])
theorem t175136_ok : checkTreeNode 11 72 12 [3,1,0,6,10,0,9,8,5,2] [11] [] t175136 = true := by
  decide +kernel
def t175135 : CertTree := (.branch false t201650 [(2,t201651)])
theorem t175135_ok : checkTreeNode 11 72 12 [3,1,0,6,11,9,10,8,5,2] [] [] t175135 = true := by
  dsimp only [t175135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201650_ok,t201651_ok]
  decide +kernel
def t175134 : CertTree := (.conflictDup 0 3 7 10)
theorem t175134_ok : checkTreeNode 11 72 12 [3,1,11,6,0,9,10,8,5,2] [] [] t175134 = true := by
  decide +kernel
def t175133 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t175133_ok : checkTreeNode 11 72 12 [3,1,0,6,0,9,10,8,5,2] [11] [] t175133 = true := by
  decide +kernel
def t175132 : CertTree := (.conflictDup 4 6 6 8)
theorem t175132_ok : checkTreeNode 11 72 12 [3,1,0,6,10,9,11,8,5,2] [] [] t175132 = true := by
  decide +kernel
def t175131 : CertTree := (.conflictDup 0 3 7 10)
theorem t175131_ok : checkTreeNode 11 72 12 [3,1,11,6,10,9,0,8,5,2] [] [] t175131 = true := by
  decide +kernel
def t175130 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t175130_ok : checkTreeNode 11 72 12 [3,1,0,6,10,9,0,8,5,2] [11] [] t175130 = true := by
  decide +kernel
def t175129 : CertTree := (.conflictDup 3 5 6 8)
theorem t175129_ok : checkTreeNode 11 72 12 [3,1,0,6,11,10,8,9,5,2] [] [] t175129 = true := by
  decide +kernel
def t175128 : CertTree := (.conflictDup 2 4 6 8)
theorem t175128_ok : checkTreeNode 11 72 12 [3,1,11,6,0,10,8,9,5,2] [] [] t175128 = true := by
  decide +kernel
def t175127 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t175127_ok : checkTreeNode 11 72 12 [3,1,0,6,0,10,8,9,5,2] [11] [] t175127 = true := by
  decide +kernel
def t175126 : CertTree := (.conflictDup 3 5 7 9)
theorem t175126_ok : checkTreeNode 11 72 12 [3,1,0,6,10,9,8,11,5,2] [] [] t175126 = true := by
  decide +kernel
def t175125 : CertTree := (.conflictDup 2 4 5 7)
theorem t175125_ok : checkTreeNode 11 72 12 [3,1,11,6,10,9,8,0,5,2] [] [] t175125 = true := by
  decide +kernel
def t175124 : CertTree := (.branch false t201647 [(2,t201648),(7,t201649)])
theorem t175124_ok : checkTreeNode 11 72 12 [3,1,0,6,10,9,8,0,5,2] [11] [] t175124 = true := by
  dsimp only [t175124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201647_ok,t201648_ok,t201649_ok]
  decide +kernel
def t175123 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t175123_ok : checkTreeNode 11 72 12 [3,1,0,6,0,9,8,11,5,2] [10] [] t175123 = true := by
  decide +kernel
def t175122 : CertTree := (.conflictDup 3 5 5 7)
theorem t175122_ok : checkTreeNode 11 72 12 [3,1,0,6,11,9,8,0,5,2] [10] [] t175122 = true := by
  decide +kernel
def t175121 : CertTree := (.conflictDup 2 4 5 7)
theorem t175121_ok : checkTreeNode 11 72 12 [3,1,11,6,0,9,8,0,5,2] [10] [] t175121 = true := by
  decide +kernel
def t175120 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t175120_ok : checkTreeNode 11 72 12 [3,1,0,6,0,9,8,0,5,2] [11,10] [] t175120 = true := by
  decide +kernel
def t175119 : CertTree := (.conflictDup 5 7 7 10)
theorem t175119_ok : checkTreeNode 11 72 12 [3,1,0,6,9,10,8,11,5,2] [] [] t175119 = true := by
  decide +kernel
def t175118 : CertTree := (.conflictDup 1 4 5 7)
theorem t175118_ok : checkTreeNode 11 72 12 [3,1,11,6,9,10,8,0,5,2] [] [] t175118 = true := by
  decide +kernel
def t175117 : CertTree := (.branch false t201644 [(2,t201645),(7,t201646)])
theorem t175117_ok : checkTreeNode 11 72 12 [3,1,0,6,9,10,8,0,5,2] [11] [] t175117 = true := by
  dsimp only [t175117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201644_ok,t201645_ok,t201646_ok]
  decide +kernel
def t175116 : CertTree := (.branch false t201641 [(5,t201642),(7,t201643)])
theorem t175116_ok : checkTreeNode 11 72 12 [3,1,10,6,9,0,8,0,5,2] [] [] t175116 = true := by
  dsimp only [t175116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201641_ok,t201642_ok,t201643_ok]
  decide +kernel
def t175115 : CertTree := (.dual 8 [(1,p 0x44731431882c518820c2)] [])
theorem t175115_ok : checkTreeNode 11 72 12 [3,1,0,6,9,0,8,11,5,2] [10] [] t175115 = true := by
  decide +kernel
def t175114 : CertTree := (.branch false t201638 [(2,t201639),(7,t201640)])
theorem t175114_ok : checkTreeNode 11 72 12 [3,1,0,6,9,11,8,0,5,2] [10] [] t175114 = true := by
  dsimp only [t175114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201638_ok,t201639_ok,t201640_ok]
  decide +kernel
def t175113 : CertTree := (.conflictDup 0 3 3 5)
theorem t175113_ok : checkTreeNode 11 72 12 [3,1,11,6,9,0,8,0,5,2] [10] [] t175113 = true := by
  decide +kernel
def t175112 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t175112_ok : checkTreeNode 11 72 12 [3,1,0,6,9,0,8,0,5,2] [11,10] [] t175112 = true := by
  decide +kernel
def t175111 : CertTree := (.conflictDup 1 4 7 9)
theorem t175111_ok : checkTreeNode 11 72 12 [3,1,9,6,0,0,8,11,5,2] [] [] t175111 = true := by
  decide +kernel
def t175110 : CertTree := (.conflictDup 0 4 5 7)
theorem t175110_ok : checkTreeNode 11 72 12 [3,1,9,6,0,11,8,0,5,2] [] [] t175110 = true := by
  decide +kernel
def t175109 : CertTree := (.branch false t201635 [(5,t201636),(7,t201637)])
theorem t175109_ok : checkTreeNode 11 72 12 [3,1,9,6,11,0,8,0,5,2] [] [] t175109 = true := by
  dsimp only [t175109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201635_ok,t201636_ok,t201637_ok]
  decide +kernel
def t175108 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t175108_ok : checkTreeNode 11 72 12 [3,1,9,6,0,0,8,0,5,2] [11] [] t175108 = true := by
  decide +kernel
def t175107 : CertTree := (.conflictDup 4 6 6 8)
theorem t175107_ok : checkTreeNode 11 72 12 [3,1,0,6,11,8,10,9,5,2] [] [] t175107 = true := by
  decide +kernel
def t175106 : CertTree := (.conflictDup 1 4 5 7)
theorem t175106_ok : checkTreeNode 11 72 12 [3,1,11,6,0,8,10,9,5,2] [] [] t175106 = true := by
  decide +kernel
def t175105 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t175105_ok : checkTreeNode 11 72 12 [3,1,0,6,0,8,10,9,5,2] [11] [] t175105 = true := by
  decide +kernel
def t175104 : CertTree := (.conflictDup 4 6 7 10)
theorem t175104_ok : checkTreeNode 11 72 12 [3,1,0,6,10,8,9,11,5,2] [] [] t175104 = true := by
  decide +kernel
def t175103 : CertTree := (.conflictDup 2 4 5 7)
theorem t175103_ok : checkTreeNode 11 72 12 [3,1,11,6,10,8,9,0,5,2] [] [] t175103 = true := by
  decide +kernel
def t175102 : CertTree := (.branch false t201632 [(2,t201633),(7,t201634)])
theorem t175102_ok : checkTreeNode 11 72 12 [3,1,0,6,10,8,9,0,5,2] [11] [] t175102 = true := by
  dsimp only [t175102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201632_ok,t201633_ok,t201634_ok]
  decide +kernel
def t175101 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t175101_ok : checkTreeNode 11 72 12 [3,1,0,6,0,8,9,11,5,2] [10] [] t175101 = true := by
  decide +kernel
def t175100 : CertTree := (.conflictDup 3 5 5 7)
theorem t175100_ok : checkTreeNode 11 72 12 [3,1,0,6,11,8,9,0,5,2] [10] [] t175100 = true := by
  decide +kernel
def t175099 : CertTree := (.conflictDup 2 4 5 7)
theorem t175099_ok : checkTreeNode 11 72 12 [3,1,11,6,0,8,9,0,5,2] [10] [] t175099 = true := by
  decide +kernel
def t175098 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t175098_ok : checkTreeNode 11 72 12 [3,1,0,6,0,8,9,0,5,2] [11,10] [] t175098 = true := by
  decide +kernel
def t175097 : CertTree := (.conflictDup 5 7 7 10)
theorem t175097_ok : checkTreeNode 11 72 12 [3,1,0,6,9,8,10,11,5,2] [] [] t175097 = true := by
  decide +kernel
def t175096 : CertTree := (.conflictDup 1 4 5 7)
theorem t175096_ok : checkTreeNode 11 72 12 [3,1,11,6,9,8,10,0,5,2] [] [] t175096 = true := by
  decide +kernel
def t175095 : CertTree := (.branch false t201629 [(2,t201630),(7,t201631)])
theorem t175095_ok : checkTreeNode 11 72 12 [3,1,0,6,9,8,10,0,5,2] [11] [] t175095 = true := by
  dsimp only [t175095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201629_ok,t201630_ok,t201631_ok]
  decide +kernel
def t175094 : CertTree := (.conflictDup 4 6 6 8)
theorem t175094_ok : checkTreeNode 11 72 12 [3,1,0,6,8,11,9,10,5,2] [] [] t175094 = true := by
  decide +kernel
def t175093 : CertTree := (.conflictDup 2 4 7 10)
theorem t175093_ok : checkTreeNode 11 72 12 [3,1,11,6,8,0,9,10,5,2] [] [] t175093 = true := by
  decide +kernel
def t175092 : CertTree := (.branch false t201626 [(2,t201627),(5,t201628)])
theorem t175092_ok : checkTreeNode 11 72 12 [3,1,0,6,8,0,9,10,5,2] [11] [] t175092 = true := by
  dsimp only [t175092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201626_ok,t201627_ok,t201628_ok]
  decide +kernel
def t175091 : CertTree := (.conflictDup 4 6 7 10)
theorem t175091_ok : checkTreeNode 11 72 12 [3,1,0,6,8,10,9,11,5,2] [] [] t175091 = true := by
  decide +kernel
def t175090 : CertTree := (.conflictDup 1 4 4 6)
theorem t175090_ok : checkTreeNode 11 72 12 [3,1,11,6,8,10,9,0,5,2] [] [] t175090 = true := by
  decide +kernel
def t175089 : CertTree := (.branch false t201623 [(2,t201624),(7,t201625)])
theorem t175089_ok : checkTreeNode 11 72 12 [3,1,0,6,8,10,9,0,5,2] [11] [] t175089 = true := by
  dsimp only [t175089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201623_ok,t201624_ok,t201625_ok]
  decide +kernel
def t175088 : CertTree := (.branch false t201621 [(2,t201622)])
theorem t175088_ok : checkTreeNode 11 72 12 [3,1,0,6,8,9,10,11,5,2] [] [] t175088 = true := by
  dsimp only [t175088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201621_ok,t201622_ok]
  decide +kernel
def t175087 : CertTree := (.conflictDup 2 4 4 6)
theorem t175087_ok : checkTreeNode 11 72 12 [3,1,11,6,8,9,10,0,5,2] [] [] t175087 = true := by
  decide +kernel
def t175086 : CertTree := (.branch false t201618 [(2,t201619),(7,t201620)])
theorem t175086_ok : checkTreeNode 11 72 12 [3,1,0,6,8,9,10,0,5,2] [11] [] t175086 = true := by
  dsimp only [t175086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201618_ok,t201619_ok,t201620_ok]
  decide +kernel
def t140589 : CertTree := (.branch false t175188 [(2,t175189),(3,t175190)])
theorem t140589_ok : checkTreeNode 11 72 11 [3,1,0,0,6,10,9,8,5,2] [] [] t140589 = true := by
  dsimp only [t140589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175188_ok,t175189_ok,t175190_ok]
  decide +kernel
def t140588 : CertTree := (.branch false t175185 [(2,t175186),(5,t175187)])
theorem t140588_ok : checkTreeNode 11 72 11 [3,1,0,10,6,0,9,8,5,2] [] [] t140588 = true := by
  dsimp only [t140588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175185_ok,t175186_ok,t175187_ok]
  decide +kernel
def t140587 : CertTree := (.dual 10000 [(3333,p 0x3463142908),(3334,p 0x63182108)] [])
theorem t140587_ok : checkTreeNode 11 72 11 [3,1,10,0,6,0,9,8,5,2] [] [] t140587 = true := by
  decide +kernel
def t140586 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t140586_ok : checkTreeNode 11 72 11 [3,1,0,0,6,0,9,8,5,2] [10] [] t140586 = true := by
  decide +kernel
def t140585 : CertTree := (.conflictDup 4 6 7 10)
theorem t140585_ok : checkTreeNode 11 72 11 [3,1,0,0,6,10,8,9,5,2] [] [] t140585 = true := by
  decide +kernel
def t140584 : CertTree := (.conflictDup 3 5 7 10)
theorem t140584_ok : checkTreeNode 11 72 11 [3,1,0,10,6,0,8,9,5,2] [] [] t140584 = true := by
  decide +kernel
def t140583 : CertTree := (.conflictDup 0 3 7 9)
theorem t140583_ok : checkTreeNode 11 72 11 [3,1,10,0,6,0,8,9,5,2] [] [] t140583 = true := by
  decide +kernel
def t140582 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t140582_ok : checkTreeNode 11 72 11 [3,1,0,0,6,0,8,9,5,2] [10] [] t140582 = true := by
  decide +kernel
def t140581 : CertTree := (.conflictDup 5 7 7 10)
theorem t140581_ok : checkTreeNode 11 72 11 [3,1,0,0,6,9,8,10,5,2] [] [] t140581 = true := by
  decide +kernel
def t140580 : CertTree := (.branch false t175182 [(2,t175183),(7,t175184)])
theorem t140580_ok : checkTreeNode 11 72 11 [3,1,0,10,6,9,8,0,5,2] [] [] t140580 = true := by
  dsimp only [t140580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175182_ok,t175183_ok,t175184_ok]
  decide +kernel
def t140579 : CertTree := (.advance 1 3 t175181)
theorem t140579_ok : checkTreeNode 11 72 11 [3,1,10,0,6,9,8,0,5,2] [] [] t140579 = true := by
  dsimp only [t140579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175181_ok]
  decide +kernel
def t140578 : CertTree := (.branch false t175177 [(2,t175178),(3,t175179),(7,t175180)])
theorem t140578_ok : checkTreeNode 11 72 11 [3,1,0,0,6,9,8,0,5,2] [10] [] t140578 = true := by
  dsimp only [t140578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175177_ok,t175178_ok,t175179_ok,t175180_ok]
  decide +kernel
def t140577 : CertTree := (.conflictDup 3 5 7 9)
theorem t140577_ok : checkTreeNode 11 72 11 [3,1,0,9,6,0,8,10,5,2] [] [] t140577 = true := by
  decide +kernel
def t140576 : CertTree := (.branch false t175174 [(2,t175175),(7,t175176)])
theorem t140576_ok : checkTreeNode 11 72 11 [3,1,0,9,6,10,8,0,5,2] [] [] t140576 = true := by
  dsimp only [t140576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175174_ok,t175175_ok,t175176_ok]
  decide +kernel
def t140575 : CertTree := (.advance 1 3 t175173)
theorem t140575_ok : checkTreeNode 11 72 11 [3,1,10,9,6,0,8,0,5,2] [] [] t140575 = true := by
  dsimp only [t140575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175173_ok]
  decide +kernel
def t140574 : CertTree := (.branch false t175169 [(2,t175170),(5,t175171),(7,t175172)])
theorem t140574_ok : checkTreeNode 11 72 11 [3,1,0,9,6,0,8,0,5,2] [10] [] t140574 = true := by
  dsimp only [t140574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175169_ok,t175170_ok,t175171_ok,t175172_ok]
  decide +kernel
def t140573 : CertTree := (.branch false t175165 [(3,t175166),(5,t175167),(7,t175168)])
theorem t140573_ok : checkTreeNode 11 72 11 [3,1,9,0,6,0,8,0,5,2] [] [] t140573 = true := by
  dsimp only [t140573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175165_ok,t175166_ok,t175167_ok,t175168_ok]
  decide +kernel
def t140572 : CertTree := (.conflictDup 5 7 7 10)
theorem t140572_ok : checkTreeNode 11 72 11 [3,1,0,0,6,8,9,10,5,2] [] [] t140572 = true := by
  decide +kernel
def t140571 : CertTree := (.branch false t175162 [(2,t175163),(7,t175164)])
theorem t140571_ok : checkTreeNode 11 72 11 [3,1,0,10,6,8,9,0,5,2] [] [] t140571 = true := by
  dsimp only [t140571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175162_ok,t175163_ok,t175164_ok]
  decide +kernel
def t140570 : CertTree := (.conflictDup 0 3 4 6)
theorem t140570_ok : checkTreeNode 11 72 11 [3,1,10,0,6,8,9,0,5,2] [] [] t140570 = true := by
  decide +kernel
def t140569 : CertTree := (.dual 3 [(1,p 0x14840b1c318818c2)] [])
theorem t140569_ok : checkTreeNode 11 72 11 [3,1,0,0,6,8,9,0,5,2] [10] [] t140569 = true := by
  decide +kernel
def t140568 : CertTree := (.conflictDup 3 5 7 9)
theorem t140568_ok : checkTreeNode 11 72 11 [3,1,0,9,6,8,0,10,5,2] [] [] t140568 = true := by
  decide +kernel
def t140567 : CertTree := (.branch false t175159 [(2,t175160),(7,t175161)])
theorem t140567_ok : checkTreeNode 11 72 11 [3,1,0,9,6,8,10,0,5,2] [] [] t140567 = true := by
  dsimp only [t140567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175159_ok,t175160_ok,t175161_ok]
  decide +kernel
def t140566 : CertTree := (.conflictDup 0 3 4 6)
theorem t140566_ok : checkTreeNode 11 72 11 [3,1,10,9,6,8,0,0,5,2] [] [] t140566 = true := by
  decide +kernel
def t140565 : CertTree := (.dual 3 [(1,p 0xa9e39cc1c318818c2)] [])
theorem t140565_ok : checkTreeNode 11 72 11 [3,1,0,9,6,8,0,0,5,2] [10] [] t140565 = true := by
  decide +kernel
def t140564 : CertTree := (.branch false t175156 [(2,t175157),(5,t175158)])
theorem t140564_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,9,10,5,2] [] [] t140564 = true := by
  dsimp only [t140564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175156_ok,t175157_ok,t175158_ok]
  decide +kernel
def t140563 : CertTree := (.branch false t175153 [(2,t175154),(7,t175155)])
theorem t140563_ok : checkTreeNode 11 72 11 [3,1,0,8,6,10,9,0,5,2] [] [] t140563 = true := by
  dsimp only [t140563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175153_ok,t175154_ok,t175155_ok]
  decide +kernel
def t140562 : CertTree := (.conflictDup 0 3 3 5)
theorem t140562_ok : checkTreeNode 11 72 11 [3,1,10,8,6,0,9,0,5,2] [] [] t140562 = true := by
  decide +kernel
def t140561 : CertTree := (.branch false t175149 [(2,t175150),(5,t175151),(7,t175152)])
theorem t140561_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,9,0,5,2] [10] [] t140561 = true := by
  dsimp only [t140561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175149_ok,t175150_ok,t175151_ok,t175152_ok]
  decide +kernel
def t140560 : CertTree := (.conflictDup 4 6 7 9)
theorem t140560_ok : checkTreeNode 11 72 11 [3,1,0,8,6,9,0,10,5,2] [] [] t140560 = true := by
  decide +kernel
def t140559 : CertTree := (.branch false t175146 [(2,t175147),(7,t175148)])
theorem t140559_ok : checkTreeNode 11 72 11 [3,1,0,8,6,9,10,0,5,2] [] [] t140559 = true := by
  dsimp only [t140559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175146_ok,t175147_ok,t175148_ok]
  decide +kernel
def t140558 : CertTree := (.conflictDup 0 3 3 5)
theorem t140558_ok : checkTreeNode 11 72 11 [3,1,10,8,6,9,0,0,5,2] [] [] t140558 = true := by
  decide +kernel
def t140557 : CertTree := (.branch false t175142 [(2,t175143),(6,t175144),(7,t175145)])
theorem t140557_ok : checkTreeNode 11 72 11 [3,1,0,8,6,9,0,0,5,2] [10] [] t140557 = true := by
  dsimp only [t140557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175142_ok,t175143_ok,t175144_ok,t175145_ok]
  decide +kernel
def t140556 : CertTree := (.branch false t175139 [(2,t175140),(4,t175141)])
theorem t140556_ok : checkTreeNode 11 72 11 [3,1,0,6,0,10,9,8,5,2] [] [] t140556 = true := by
  dsimp only [t140556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175139_ok,t175140_ok,t175141_ok]
  decide +kernel
def t140555 : CertTree := (.branch false t175136 [(2,t175137),(5,t175138)])
theorem t140555_ok : checkTreeNode 11 72 11 [3,1,0,6,10,0,9,8,5,2] [] [] t140555 = true := by
  dsimp only [t140555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175136_ok,t175137_ok,t175138_ok]
  decide +kernel
def t140554 : CertTree := (.conflictDup 1 4 6 8)
theorem t140554_ok : checkTreeNode 11 72 11 [3,1,10,6,0,0,9,8,5,2] [] [] t140554 = true := by
  decide +kernel
def t140553 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t140553_ok : checkTreeNode 11 72 11 [3,1,0,6,0,0,9,8,5,2] [10] [] t140553 = true := by
  decide +kernel
def t140552 : CertTree := (.branch false t175133 [(2,t175134),(4,t175135)])
theorem t140552_ok : checkTreeNode 11 72 11 [3,1,0,6,0,9,10,8,5,2] [] [] t140552 = true := by
  dsimp only [t140552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175133_ok,t175134_ok,t175135_ok]
  decide +kernel
def t140551 : CertTree := (.branch false t175130 [(2,t175131),(6,t175132)])
theorem t140551_ok : checkTreeNode 11 72 11 [3,1,0,6,10,9,0,8,5,2] [] [] t140551 = true := by
  dsimp only [t140551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175130_ok,t175131_ok,t175132_ok]
  decide +kernel
def t140550 : CertTree := (.dual 8 [(1,p 0x2239cc3452902946),(1,p 0x447398314a),(2,p 0x739c294a)] [])
theorem t140550_ok : checkTreeNode 11 72 11 [3,1,10,6,0,9,0,8,5,2] [] [] t140550 = true := by
  decide +kernel
def t140549 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t140549_ok : checkTreeNode 11 72 11 [3,1,0,6,0,9,0,8,5,2] [10] [] t140549 = true := by
  decide +kernel
def t140548 : CertTree := (.branch false t175127 [(2,t175128),(4,t175129)])
theorem t140548_ok : checkTreeNode 11 72 11 [3,1,0,6,0,10,8,9,5,2] [] [] t140548 = true := by
  dsimp only [t140548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175127_ok,t175128_ok,t175129_ok]
  decide +kernel
def t140547 : CertTree := (.conflictDup 3 5 7 10)
theorem t140547_ok : checkTreeNode 11 72 11 [3,1,0,6,10,0,8,9,5,2] [] [] t140547 = true := by
  decide +kernel
def t140546 : CertTree := (.conflictDup 2 4 7 10)
theorem t140546_ok : checkTreeNode 11 72 11 [3,1,10,6,0,0,8,9,5,2] [] [] t140546 = true := by
  decide +kernel
def t140545 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t140545_ok : checkTreeNode 11 72 11 [3,1,0,6,0,0,8,9,5,2] [10] [] t140545 = true := by
  decide +kernel
def t140544 : CertTree := (.conflictDup 5 7 7 10)
theorem t140544_ok : checkTreeNode 11 72 11 [3,1,0,6,0,9,8,10,5,2] [] [] t140544 = true := by
  decide +kernel
def t140543 : CertTree := (.branch false t175124 [(2,t175125),(7,t175126)])
theorem t140543_ok : checkTreeNode 11 72 11 [3,1,0,6,10,9,8,0,5,2] [] [] t140543 = true := by
  dsimp only [t140543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175124_ok,t175125_ok,t175126_ok]
  decide +kernel
def t140542 : CertTree := (.conflictDup 1 4 5 7)
theorem t140542_ok : checkTreeNode 11 72 11 [3,1,10,6,0,9,8,0,5,2] [] [] t140542 = true := by
  decide +kernel
def t140541 : CertTree := (.branch false t175120 [(2,t175121),(4,t175122),(7,t175123)])
theorem t140541_ok : checkTreeNode 11 72 11 [3,1,0,6,0,9,8,0,5,2] [10] [] t140541 = true := by
  dsimp only [t140541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175120_ok,t175121_ok,t175122_ok,t175123_ok]
  decide +kernel
def t140540 : CertTree := (.conflictDup 3 5 7 9)
theorem t140540_ok : checkTreeNode 11 72 11 [3,1,0,6,9,0,8,10,5,2] [] [] t140540 = true := by
  decide +kernel
def t140539 : CertTree := (.branch false t175117 [(2,t175118),(7,t175119)])
theorem t140539_ok : checkTreeNode 11 72 11 [3,1,0,6,9,10,8,0,5,2] [] [] t140539 = true := by
  dsimp only [t140539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175117_ok,t175118_ok,t175119_ok]
  decide +kernel
def t140538 : CertTree := (.advance 1 3 t175116)
theorem t140538_ok : checkTreeNode 11 72 11 [3,1,10,6,9,0,8,0,5,2] [] [] t140538 = true := by
  dsimp only [t140538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175116_ok]
  decide +kernel
def t140537 : CertTree := (.branch false t175112 [(2,t175113),(5,t175114),(7,t175115)])
theorem t140537_ok : checkTreeNode 11 72 11 [3,1,0,6,9,0,8,0,5,2] [10] [] t140537 = true := by
  dsimp only [t140537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175112_ok,t175113_ok,t175114_ok,t175115_ok]
  decide +kernel
def t140536 : CertTree := (.branch false t175108 [(4,t175109),(5,t175110),(7,t175111)])
theorem t140536_ok : checkTreeNode 11 72 11 [3,1,9,6,0,0,8,0,5,2] [] [] t140536 = true := by
  dsimp only [t140536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175108_ok,t175109_ok,t175110_ok,t175111_ok]
  decide +kernel
def t140535 : CertTree := (.branch false t175105 [(2,t175106),(4,t175107)])
theorem t140535_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,10,9,5,2] [] [] t140535 = true := by
  dsimp only [t140535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175105_ok,t175106_ok,t175107_ok]
  decide +kernel
def t140534 : CertTree := (.conflictDup 3 5 7 10)
theorem t140534_ok : checkTreeNode 11 72 11 [3,1,0,6,10,8,0,9,5,2] [] [] t140534 = true := by
  decide +kernel
def t140533 : CertTree := (.conflictDup 2 4 7 10)
theorem t140533_ok : checkTreeNode 11 72 11 [3,1,10,6,0,8,0,9,5,2] [] [] t140533 = true := by
  decide +kernel
def t140532 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t140532_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,0,9,5,2] [10] [] t140532 = true := by
  decide +kernel
def t140531 : CertTree := (.conflictDup 5 7 7 10)
theorem t140531_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,9,10,5,2] [] [] t140531 = true := by
  decide +kernel
def t140530 : CertTree := (.branch false t175102 [(2,t175103),(7,t175104)])
theorem t140530_ok : checkTreeNode 11 72 11 [3,1,0,6,10,8,9,0,5,2] [] [] t140530 = true := by
  dsimp only [t140530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175102_ok,t175103_ok,t175104_ok]
  decide +kernel
def t140529 : CertTree := (.conflictDup 1 4 5 7)
theorem t140529_ok : checkTreeNode 11 72 11 [3,1,10,6,0,8,9,0,5,2] [] [] t140529 = true := by
  decide +kernel
def t140528 : CertTree := (.branch false t175098 [(2,t175099),(4,t175100),(7,t175101)])
theorem t140528_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,9,0,5,2] [10] [] t140528 = true := by
  dsimp only [t140528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175098_ok,t175099_ok,t175100_ok,t175101_ok]
  decide +kernel
def t140527 : CertTree := (.conflictDup 4 6 7 10)
theorem t140527_ok : checkTreeNode 11 72 11 [3,1,0,6,9,8,0,10,5,2] [] [] t140527 = true := by
  decide +kernel
def t140526 : CertTree := (.branch false t175095 [(2,t175096),(7,t175097)])
theorem t140526_ok : checkTreeNode 11 72 11 [3,1,0,6,9,8,10,0,5,2] [] [] t140526 = true := by
  dsimp only [t140526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175095_ok,t175096_ok,t175097_ok]
  decide +kernel
def t140525 : CertTree := (.conflictDup 1 4 4 6)
theorem t140525_ok : checkTreeNode 11 72 11 [3,1,10,6,9,8,0,0,5,2] [] [] t140525 = true := by
  decide +kernel
def t140524 : CertTree := (.dual 5 [(1,p 0xaa239cc24418818c2),(1,p 0x2239ce)] [])
theorem t140524_ok : checkTreeNode 11 72 11 [3,1,0,6,9,8,0,0,5,2] [10] [] t140524 = true := by
  decide +kernel
def t140523 : CertTree := (.branch false t175092 [(2,t175093),(5,t175094)])
theorem t140523_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,9,10,5,2] [] [] t140523 = true := by
  dsimp only [t140523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175092_ok,t175093_ok,t175094_ok]
  decide +kernel
def t140522 : CertTree := (.branch false t175089 [(2,t175090),(7,t175091)])
theorem t140522_ok : checkTreeNode 11 72 11 [3,1,0,6,8,10,9,0,5,2] [] [] t140522 = true := by
  dsimp only [t140522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175089_ok,t175090_ok,t175091_ok]
  decide +kernel
def t140521 : CertTree := (.conflictDup 0 3 3 5)
theorem t140521_ok : checkTreeNode 11 72 11 [3,1,10,6,8,0,9,0,5,2] [] [] t140521 = true := by
  decide +kernel
def t140520 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t140520_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,9,0,5,2] [10] [] t140520 = true := by
  decide +kernel
def t140519 : CertTree := (.conflictDup 4 6 7 10)
theorem t140519_ok : checkTreeNode 11 72 11 [3,1,0,6,8,9,0,10,5,2] [] [] t140519 = true := by
  decide +kernel
def t140518 : CertTree := (.branch false t175086 [(2,t175087),(7,t175088)])
theorem t140518_ok : checkTreeNode 11 72 11 [3,1,0,6,8,9,10,0,5,2] [] [] t140518 = true := by
  dsimp only [t140518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175086_ok,t175087_ok,t175088_ok]
  decide +kernel
def t140517 : CertTree := (.conflictDup 1 4 4 6)
theorem t140517_ok : checkTreeNode 11 72 11 [3,1,10,6,8,9,0,0,5,2] [] [] t140517 = true := by
  decide +kernel
def t140516 : CertTree := (.dual 5 [(1,p 0xaa239cc24418818c2),(1,p 0x2239ce)] [])
theorem t140516_ok : checkTreeNode 11 72 11 [3,1,0,6,8,9,0,0,5,2] [10] [] t140516 = true := by
  decide +kernel
def t101337 : CertTree := (.branch false t140586 [(2,t140587),(3,t140588),(5,t140589)])
theorem t101337_ok : checkTreeNode 11 72 10 [3,1,0,0,6,0,9,8,5,2] [] [] t101337 = true := by
  dsimp only [t101337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140586_ok,t140587_ok,t140588_ok,t140589_ok]
  decide +kernel
def t101336 : CertTree := (.conflictDup 4 6 7 10)
theorem t101336_ok : checkTreeNode 11 72 10 [3,1,0,0,6,9,0,8,5,2] [] [] t101336 = true := by
  decide +kernel
def t101335 : CertTree := (.conflictDup 3 5 7 10)
theorem t101335_ok : checkTreeNode 11 72 10 [3,1,0,9,6,0,0,8,5,2] [] [] t101335 = true := by
  decide +kernel
def t101334 : CertTree := (.conflictDup 0 3 7 9)
theorem t101334_ok : checkTreeNode 11 72 10 [3,1,9,0,6,0,0,8,5,2] [] [] t101334 = true := by
  decide +kernel
def t101333 : CertTree := (.dual 3 [(1,p 0x1e78c628b1c318818c2)] [])
theorem t101333_ok : checkTreeNode 11 72 10 [3,1,0,0,6,0,0,8,5,2] [9] [] t101333 = true := by
  decide +kernel
def t101332 : CertTree := (.branch false t140582 [(2,t140583),(3,t140584),(5,t140585)])
theorem t101332_ok : checkTreeNode 11 72 10 [3,1,0,0,6,0,8,9,5,2] [] [] t101332 = true := by
  dsimp only [t101332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140582_ok,t140583_ok,t140584_ok,t140585_ok]
  decide +kernel
def t101331 : CertTree := (.branch false t140578 [(2,t140579),(3,t140580),(7,t140581)])
theorem t101331_ok : checkTreeNode 11 72 10 [3,1,0,0,6,9,8,0,5,2] [] [] t101331 = true := by
  dsimp only [t101331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140578_ok,t140579_ok,t140580_ok,t140581_ok]
  decide +kernel
def t101330 : CertTree := (.branch false t140574 [(2,t140575),(5,t140576),(7,t140577)])
theorem t101330_ok : checkTreeNode 11 72 10 [3,1,0,9,6,0,8,0,5,2] [] [] t101330 = true := by
  dsimp only [t101330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140574_ok,t140575_ok,t140576_ok,t140577_ok]
  decide +kernel
def t101329 : CertTree := (.advance 1 3 t140573)
theorem t101329_ok : checkTreeNode 11 72 10 [3,1,9,0,6,0,8,0,5,2] [] [] t101329 = true := by
  dsimp only [t101329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140573_ok]
  decide +kernel
def t101328 : CertTree := (.dual 5 [(1,p 0x54841c78c628b1c318818c2),(1,p 0x10840631848e18c4),(1,p 0x63182108)] [])
theorem t101328_ok : checkTreeNode 11 72 10 [3,1,0,0,6,0,8,0,5,2] [9] [] t101328 = true := by
  decide +kernel
def t101327 : CertTree := (.conflictDup 4 6 7 9)
theorem t101327_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,0,9,5,2] [] [] t101327 = true := by
  decide +kernel
def t101326 : CertTree := (.branch false t140569 [(2,t140570),(3,t140571),(7,t140572)])
theorem t101326_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,9,0,5,2] [] [] t101326 = true := by
  dsimp only [t101326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140569_ok,t140570_ok,t140571_ok,t140572_ok]
  decide +kernel
def t101325 : CertTree := (.branch false t140565 [(2,t140566),(6,t140567),(7,t140568)])
theorem t101325_ok : checkTreeNode 11 72 10 [3,1,0,9,6,8,0,0,5,2] [] [] t101325 = true := by
  dsimp only [t101325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140565_ok,t140566_ok,t140567_ok,t140568_ok]
  decide +kernel
def t101324 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t101324_ok : checkTreeNode 11 72 10 [3,1,9,0,6,8,0,0,5,2] [] [] t101324 = true := by
  decide +kernel
def t101323 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t101323_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,0,0,5,2] [9] [] t101323 = true := by
  decide +kernel
def t101322 : CertTree := (.conflictDup 3 5 7 9)
theorem t101322_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,0,9,5,2] [] [] t101322 = true := by
  decide +kernel
def t101321 : CertTree := (.branch false t140561 [(2,t140562),(5,t140563),(7,t140564)])
theorem t101321_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,9,0,5,2] [] [] t101321 = true := by
  dsimp only [t101321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140561_ok,t140562_ok,t140563_ok,t140564_ok]
  decide +kernel
def t101320 : CertTree := (.branch false t140557 [(2,t140558),(6,t140559),(7,t140560)])
theorem t101320_ok : checkTreeNode 11 72 10 [3,1,0,8,6,9,0,0,5,2] [] [] t101320 = true := by
  dsimp only [t101320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140557_ok,t140558_ok,t140559_ok,t140560_ok]
  decide +kernel
def t101319 : CertTree := (.dual 1 [(1,p 0x89e318c)] [])
theorem t101319_ok : checkTreeNode 11 72 10 [3,1,9,8,6,0,0,0,5,2] [] [] t101319 = true := by
  decide +kernel
def t101318 : CertTree := (.dual 10000 [(3333,p 0x2a79a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t101318_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,0,0,5,2] [9] [] t101318 = true := by
  decide +kernel
def t101317 : CertTree := (.branch false t140553 [(2,t140554),(4,t140555),(5,t140556)])
theorem t101317_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,9,8,5,2] [] [] t101317 = true := by
  dsimp only [t101317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140553_ok,t140554_ok,t140555_ok,t140556_ok]
  decide +kernel
def t101316 : CertTree := (.branch false t140549 [(2,t140550),(4,t140551),(6,t140552)])
theorem t101316_ok : checkTreeNode 11 72 10 [3,1,0,6,0,9,0,8,5,2] [] [] t101316 = true := by
  dsimp only [t101316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140549_ok,t140550_ok,t140551_ok,t140552_ok]
  decide +kernel
def t101315 : CertTree := (.conflictDup 3 5 7 10)
theorem t101315_ok : checkTreeNode 11 72 10 [3,1,0,6,9,0,0,8,5,2] [] [] t101315 = true := by
  decide +kernel
def t101314 : CertTree := (.conflictDup 2 4 7 10)
theorem t101314_ok : checkTreeNode 11 72 10 [3,1,9,6,0,0,0,8,5,2] [] [] t101314 = true := by
  decide +kernel
def t101313 : CertTree := (.dual 10 [(1,p 0x2a89e31482c418820c2),(1,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t101313_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,0,8,5,2] [9] [] t101313 = true := by
  decide +kernel
def t101312 : CertTree := (.branch false t140545 [(2,t140546),(4,t140547),(5,t140548)])
theorem t101312_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,8,9,5,2] [] [] t101312 = true := by
  dsimp only [t101312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140545_ok,t140546_ok,t140547_ok,t140548_ok]
  decide +kernel
def t101311 : CertTree := (.branch false t140541 [(2,t140542),(4,t140543),(7,t140544)])
theorem t101311_ok : checkTreeNode 11 72 10 [3,1,0,6,0,9,8,0,5,2] [] [] t101311 = true := by
  dsimp only [t101311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140541_ok,t140542_ok,t140543_ok,t140544_ok]
  decide +kernel
def t101310 : CertTree := (.branch false t140537 [(2,t140538),(5,t140539),(7,t140540)])
theorem t101310_ok : checkTreeNode 11 72 10 [3,1,0,6,9,0,8,0,5,2] [] [] t101310 = true := by
  dsimp only [t101310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140537_ok,t140538_ok,t140539_ok,t140540_ok]
  decide +kernel
def t101309 : CertTree := (.advance 1 3 t140536)
theorem t101309_ok : checkTreeNode 11 72 10 [3,1,9,6,0,0,8,0,5,2] [] [] t101309 = true := by
  dsimp only [t101309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140536_ok]
  decide +kernel
def t101308 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t101308_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,8,0,5,2] [9] [] t101308 = true := by
  decide +kernel
def t101307 : CertTree := (.branch false t140532 [(2,t140533),(4,t140534),(6,t140535)])
theorem t101307_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,0,9,5,2] [] [] t101307 = true := by
  dsimp only [t101307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140532_ok,t140533_ok,t140534_ok,t140535_ok]
  decide +kernel
def t101306 : CertTree := (.branch false t140528 [(2,t140529),(4,t140530),(7,t140531)])
theorem t101306_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,9,0,5,2] [] [] t101306 = true := by
  dsimp only [t101306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140528_ok,t140529_ok,t140530_ok,t140531_ok]
  decide +kernel
def t101305 : CertTree := (.branch false t140524 [(2,t140525),(6,t140526),(7,t140527)])
theorem t101305_ok : checkTreeNode 11 72 10 [3,1,0,6,9,8,0,0,5,2] [] [] t101305 = true := by
  dsimp only [t101305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140524_ok,t140525_ok,t140526_ok,t140527_ok]
  decide +kernel
def t101304 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t101304_ok : checkTreeNode 11 72 10 [3,1,9,6,0,8,0,0,5,2] [] [] t101304 = true := by
  decide +kernel
def t101303 : CertTree := (.dual 10002 [(1667,p 0x5511ce61a314824418820c2),(3333,p 0x44739c294a)] [])
theorem t101303_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,0,0,5,2] [9] [] t101303 = true := by
  decide +kernel
def t101302 : CertTree := (.conflictDup 3 5 7 9)
theorem t101302_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,0,9,5,2] [] [] t101302 = true := by
  decide +kernel
def t101301 : CertTree := (.branch false t140520 [(2,t140521),(5,t140522),(7,t140523)])
theorem t101301_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,9,0,5,2] [] [] t101301 = true := by
  dsimp only [t101301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140520_ok,t140521_ok,t140522_ok,t140523_ok]
  decide +kernel
def t101300 : CertTree := (.branch false t140516 [(2,t140517),(6,t140518),(7,t140519)])
theorem t101300_ok : checkTreeNode 11 72 10 [3,1,0,6,8,9,0,0,5,2] [] [] t101300 = true := by
  dsimp only [t101300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140516_ok,t140517_ok,t140518_ok,t140519_ok]
  decide +kernel
def t101299 : CertTree := (.dual 10001 [(556,p 0x5554473143188),(555,p 0x5513c73143188),(3889,p 0x89e318c)] [])
theorem t101299_ok : checkTreeNode 11 72 10 [3,1,9,6,8,0,0,0,5,2] [] [] t101299 = true := by
  decide +kernel
def t101298 : CertTree := (.dual 10001 [(556,p 0x55544731431882c518828c2),(555,p 0x5513c731431882c518828c2),(3889,p 0x89e318c)] [])
theorem t101298_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,0,0,5,2] [9] [] t101298 = true := by
  decide +kernel
def t62516 : CertTree := (.branch false t101333 [(2,t101334),(3,t101335),(5,t101336),(6,t101337)])
theorem t62516_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,0,8,5,2] [] [] t62516 = true := by
  dsimp only [t62516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101333_ok,t101334_ok,t101335_ok,t101336_ok,t101337_ok]
  decide +kernel
def t62515 : CertTree := (.branch false t101328 [(2,t101329),(3,t101330),(5,t101331),(7,t101332)])
theorem t62515_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,8,0,5,2] [] [] t62515 = true := by
  dsimp only [t62515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101328_ok,t101329_ok,t101330_ok,t101331_ok,t101332_ok]
  decide +kernel
def t62514 : CertTree := (.branch false t101323 [(2,t101324),(3,t101325),(6,t101326),(7,t101327)])
theorem t62514_ok : checkTreeNode 11 72 9 [3,1,0,0,6,8,0,0,5,2] [] [] t62514 = true := by
  dsimp only [t62514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101323_ok,t101324_ok,t101325_ok,t101326_ok,t101327_ok]
  decide +kernel
def t62513 : CertTree := (.branch false t101318 [(2,t101319),(5,t101320),(6,t101321),(7,t101322)])
theorem t62513_ok : checkTreeNode 11 72 9 [3,1,0,8,6,0,0,0,5,2] [] [] t62513 = true := by
  dsimp only [t62513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101318_ok,t101319_ok,t101320_ok,t101321_ok,t101322_ok]
  decide +kernel
def t62512 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t62512_ok : checkTreeNode 11 72 9 [3,1,8,0,6,0,0,0,5,2] [] [] t62512 = true := by
  decide +kernel
def t62511 : CertTree := (.dual 3 [(1,p 0xa9e78c628b1c318818c2)] [])
theorem t62511_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,0,0,5,2] [8] [] t62511 = true := by
  decide +kernel
def t62510 : CertTree := (.branch false t101313 [(2,t101314),(4,t101315),(5,t101316),(6,t101317)])
theorem t62510_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,0,8,5,2] [] [] t62510 = true := by
  dsimp only [t62510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101313_ok,t101314_ok,t101315_ok,t101316_ok,t101317_ok]
  decide +kernel
def t62509 : CertTree := (.branch false t101308 [(2,t101309),(4,t101310),(5,t101311),(7,t101312)])
theorem t62509_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,8,0,5,2] [] [] t62509 = true := by
  dsimp only [t62509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101308_ok,t101309_ok,t101310_ok,t101311_ok,t101312_ok]
  decide +kernel
def t62508 : CertTree := (.branch false t101303 [(2,t101304),(4,t101305),(6,t101306),(7,t101307)])
theorem t62508_ok : checkTreeNode 11 72 9 [3,1,0,6,0,8,0,0,5,2] [] [] t62508 = true := by
  dsimp only [t62508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101303_ok,t101304_ok,t101305_ok,t101306_ok,t101307_ok]
  decide +kernel
def t62507 : CertTree := (.branch false t101298 [(2,t101299),(5,t101300),(6,t101301),(7,t101302)])
theorem t62507_ok : checkTreeNode 11 72 9 [3,1,0,6,8,0,0,0,5,2] [] [] t62507 = true := by
  dsimp only [t62507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101298_ok,t101299_ok,t101300_ok,t101301_ok,t101302_ok]
  decide +kernel
def t62506 : CertTree := (.dual 5 [(1,p 0xaa279a2948),(1,p 0x2279a294a),(1,p 0x79a294a)] [])
theorem t62506_ok : checkTreeNode 11 72 9 [3,1,8,6,0,0,0,0,5,2] [] [] t62506 = true := by
  decide +kernel
def t62505 : CertTree := (.dual 5 [(1,p 0xaa279a294824418818c2),(1,p 0x2279a294a),(1,p 0x79a294a)] [])
theorem t62505_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,0,0,5,2] [8] [] t62505 = true := by
  decide +kernel
def t31903 : CertTree := (.branch false t62511 [(2,t62512),(3,t62513),(5,t62514),(6,t62515),(7,t62516)])
theorem t31903_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,0,0,5,2] [] [] t31903 = true := by
  dsimp only [t31903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62511_ok,t62512_ok,t62513_ok,t62514_ok,t62515_ok,t62516_ok]
  decide +kernel
def t31902 : CertTree := (.branch false t62505 [(2,t62506),(4,t62507),(5,t62508),(6,t62509),(7,t62510)])
theorem t31902_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,0,0,5,2] [] [] t31902 = true := by
  dsimp only [t31902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62505_ok,t62506_ok,t62507_ok,t62508_ok,t62509_ok,t62510_ok]
  decide +kernel
def t13354 : CertTree := (.advance 8 10 t31903)
theorem t13354_ok : checkTreeNode 11 72 7 [3,1,0,0,6,0,0,0,5,2] [] [] t13354 = true := by
  dsimp only [t13354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31903_ok]
  decide +kernel
def t13353 : CertTree := (.advance 8 10 t31902)
theorem t13353_ok : checkTreeNode 11 72 7 [3,1,0,6,0,0,0,0,5,2] [] [] t13353 = true := by
  dsimp only [t13353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31902_ok]
  decide +kernel
end Pure11L72
