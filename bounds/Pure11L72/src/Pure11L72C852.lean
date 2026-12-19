import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230183 : CertTree := (.conflictDup 3 6 7 10)
theorem t230183_ok : checkTreeNode 11 72 18 [8,1,10,4,12,6,7,17,2,3] [] [] t230183 = true := by
  decide +kernel
def t230182 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230182_ok : checkTreeNode 11 72 18 [8,1,10,4,12,6,7,0,2,3] [17] [] t230182 = true := by
  decide +kernel
def t229490 : CertTree := (.branch false t230182 [(7,t230183)])
theorem t229490_ok : checkTreeNode 11 72 17 [8,1,10,4,12,6,7,0,2,3] [] [] t229490 = true := by
  dsimp only [t229490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230182_ok,t230183_ok]
  decide +kernel
def t227715 : CertTree := (.advance 3 5 t229490)
theorem t227715_ok : checkTreeNode 11 72 16 [8,1,10,4,12,6,7,0,2,3] [] [] t227715 = true := by
  dsimp only [t227715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229490_ok]
  decide +kernel
def t224358 : CertTree := (.advance 1 4 t227715)
theorem t224358_ok : checkTreeNode 11 72 15 [8,1,10,4,12,6,7,0,2,3] [] [] t224358 = true := by
  dsimp only [t224358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227715_ok]
  decide +kernel
def t224357 : CertTree := (.conflictDup 1 5 6 9)
theorem t224357_ok : checkTreeNode 11 72 15 [7,1,14,4,6,9,12,11,2,3] [] [] t224357 = true := by
  decide +kernel
def t224356 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224356_ok : checkTreeNode 11 72 15 [7,1,0,4,6,9,12,11,2,3] [14] [] t224356 = true := by
  decide +kernel
def t224355 : CertTree := (.conflictDup 1 4 6 9)
theorem t224355_ok : checkTreeNode 11 72 15 [6,1,14,4,12,11,9,8,2,3] [] [] t224355 = true := by
  decide +kernel
def t224354 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224354_ok : checkTreeNode 11 72 15 [6,1,0,4,12,11,9,8,2,3] [14] [] t224354 = true := by
  decide +kernel
def t224353 : CertTree := (.conflictDup 1 4 6 9)
theorem t224353_ok : checkTreeNode 11 72 15 [6,1,14,4,11,12,9,8,2,3] [] [] t224353 = true := by
  decide +kernel
def t224352 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224352_ok : checkTreeNode 11 72 15 [6,1,0,4,11,12,9,8,2,3] [14] [] t224352 = true := by
  decide +kernel
def t216660 : CertTree := (.advance 2 4 t224358)
theorem t216660_ok : checkTreeNode 11 72 14 [8,1,10,4,12,6,7,0,2,3] [] [] t216660 = true := by
  dsimp only [t216660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224358_ok]
  decide +kernel
def t216659 : CertTree := (.branch false t224356 [(2,t224357)])
theorem t216659_ok : checkTreeNode 11 72 14 [7,1,0,4,6,9,12,11,2,3] [] [] t216659 = true := by
  dsimp only [t216659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224356_ok,t224357_ok]
  decide +kernel
def t216658 : CertTree := (.conflictDup 2 4 7 10)
theorem t216658_ok : checkTreeNode 11 72 14 [7,1,13,4,6,9,11,12,2,3] [] [] t216658 = true := by
  decide +kernel
def t216657 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216657_ok : checkTreeNode 11 72 14 [7,1,0,4,6,9,11,12,2,3] [13] [] t216657 = true := by
  decide +kernel
def t216656 : CertTree := (.branch false t224354 [(2,t224355)])
theorem t216656_ok : checkTreeNode 11 72 14 [6,1,0,4,12,11,9,8,2,3] [] [] t216656 = true := by
  dsimp only [t216656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224354_ok,t224355_ok]
  decide +kernel
def t216655 : CertTree := (.branch false t224352 [(2,t224353)])
theorem t216655_ok : checkTreeNode 11 72 14 [6,1,0,4,11,12,9,8,2,3] [] [] t216655 = true := by
  dsimp only [t216655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224352_ok,t224353_ok]
  decide +kernel
def t216654 : CertTree := (.conflictDup 0 3 7 10)
theorem t216654_ok : checkTreeNode 11 72 14 [6,1,11,4,10,9,8,13,2,3] [] [] t216654 = true := by
  decide +kernel
def t216653 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t216653_ok : checkTreeNode 11 72 14 [6,1,11,4,10,9,8,0,2,3] [13] [] t216653 = true := by
  decide +kernel
def t216652 : CertTree := (.conflictDup 4 6 6 9)
theorem t216652_ok : checkTreeNode 11 72 14 [6,1,0,4,8,13,10,9,2,3] [] [] t216652 = true := by
  decide +kernel
def t216651 : CertTree := (.conflictDup 1 3 7 10)
theorem t216651_ok : checkTreeNode 11 72 14 [6,1,13,4,8,0,10,9,2,3] [] [] t216651 = true := by
  decide +kernel
def t216650 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216650_ok : checkTreeNode 11 72 14 [6,1,0,4,8,0,10,9,2,3] [13] [] t216650 = true := by
  decide +kernel
def t216649 : CertTree := (.conflictDup 3 6 6 8)
theorem t216649_ok : checkTreeNode 11 72 14 [6,1,0,4,8,10,13,9,2,3] [] [] t216649 = true := by
  decide +kernel
def t216648 : CertTree := (.conflictDup 1 3 7 10)
theorem t216648_ok : checkTreeNode 11 72 14 [6,1,13,4,8,10,0,9,2,3] [] [] t216648 = true := by
  decide +kernel
def t216647 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t216647_ok : checkTreeNode 11 72 14 [6,1,0,4,8,10,0,9,2,3] [13] [] t216647 = true := by
  decide +kernel
def t200760 : CertTree := (.conflictDup 2 4 7 9)
theorem t200760_ok : checkTreeNode 11 72 13 [8,1,10,4,0,6,7,12,2,3] [] [] t200760 = true := by
  decide +kernel
def t200759 : CertTree := (.advance 5 7 t216660)
theorem t200759_ok : checkTreeNode 11 72 13 [8,1,10,4,12,6,7,0,2,3] [] [] t200759 = true := by
  dsimp only [t200759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216660_ok]
  decide +kernel
def t200758 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t200758_ok : checkTreeNode 11 72 13 [8,1,10,4,0,6,7,0,2,3] [12] [] t200758 = true := by
  decide +kernel
def t200757 : CertTree := (.conflictDup 3 6 7 10)
theorem t200757_ok : checkTreeNode 11 72 13 [9,1,0,4,7,6,8,12,2,3] [] [] t200757 = true := by
  decide +kernel
def t200756 : CertTree := (.conflictDup 1 3 4 6)
theorem t200756_ok : checkTreeNode 11 72 13 [9,1,12,4,7,6,8,0,2,3] [] [] t200756 = true := by
  decide +kernel
def t200755 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200755_ok : checkTreeNode 11 72 13 [9,1,0,4,7,6,8,0,2,3] [12] [] t200755 = true := by
  decide +kernel
def t200754 : CertTree := (.conflictDup 3 6 7 10)
theorem t200754_ok : checkTreeNode 11 72 13 [8,1,0,4,7,6,10,12,2,3] [] [] t200754 = true := by
  decide +kernel
def t200753 : CertTree := (.conflictDup 2 4 5 7)
theorem t200753_ok : checkTreeNode 11 72 13 [8,1,12,4,7,6,10,0,2,3] [] [] t200753 = true := by
  decide +kernel
def t200752 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200752_ok : checkTreeNode 11 72 13 [8,1,0,4,7,6,10,0,2,3] [12] [] t200752 = true := by
  decide +kernel
def t200751 : CertTree := (.conflictDup 3 5 5 7)
theorem t200751_ok : checkTreeNode 11 72 13 [7,1,0,4,12,6,10,9,2,3] [] [] t200751 = true := by
  decide +kernel
def t200750 : CertTree := (.conflictDup 0 4 6 10)
theorem t200750_ok : checkTreeNode 11 72 13 [7,1,12,4,0,6,10,9,2,3] [] [] t200750 = true := by
  decide +kernel
def t200749 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200749_ok : checkTreeNode 11 72 13 [7,1,0,4,0,6,10,9,2,3] [12] [] t200749 = true := by
  decide +kernel
def t200748 : CertTree := (.conflictDup 4 6 6 8)
theorem t200748_ok : checkTreeNode 11 72 13 [8,1,0,4,6,12,7,11,2,3] [] [] t200748 = true := by
  decide +kernel
def t200747 : CertTree := (.conflictDup 2 4 7 10)
theorem t200747_ok : checkTreeNode 11 72 13 [8,1,12,4,6,0,7,11,2,3] [] [] t200747 = true := by
  decide +kernel
def t200746 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200746_ok : checkTreeNode 11 72 13 [8,1,0,4,6,0,7,11,2,3] [12] [] t200746 = true := by
  decide +kernel
def t200745 : CertTree := (.conflictDup 4 6 7 10)
theorem t200745_ok : checkTreeNode 11 72 13 [8,1,0,4,6,11,7,12,2,3] [] [] t200745 = true := by
  decide +kernel
def t200744 : CertTree := (.conflictDup 1 4 4 6)
theorem t200744_ok : checkTreeNode 11 72 13 [8,1,12,4,6,11,7,0,2,3] [] [] t200744 = true := by
  decide +kernel
def t200743 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200743_ok : checkTreeNode 11 72 13 [8,1,0,4,6,11,7,0,2,3] [12] [] t200743 = true := by
  decide +kernel
def t200742 : CertTree := (.conflictDup 3 6 7 10)
theorem t200742_ok : checkTreeNode 11 72 13 [8,1,0,4,6,7,11,12,2,3] [] [] t200742 = true := by
  decide +kernel
def t200741 : CertTree := (.conflictDup 1 3 4 6)
theorem t200741_ok : checkTreeNode 11 72 13 [8,1,12,4,6,7,11,0,2,3] [] [] t200741 = true := by
  decide +kernel
def t200740 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200740_ok : checkTreeNode 11 72 13 [8,1,0,4,6,7,11,0,2,3] [12] [] t200740 = true := by
  decide +kernel
def t200739 : CertTree := (.conflictDup 3 6 6 9)
theorem t200739_ok : checkTreeNode 11 72 13 [7,1,0,4,6,12,9,11,2,3] [] [] t200739 = true := by
  decide +kernel
def t200738 : CertTree := (.conflictDup 2 4 7 10)
theorem t200738_ok : checkTreeNode 11 72 13 [7,1,12,4,6,0,9,11,2,3] [] [] t200738 = true := by
  decide +kernel
def t200737 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200737_ok : checkTreeNode 11 72 13 [7,1,0,4,6,0,9,11,2,3] [12] [] t200737 = true := by
  decide +kernel
def t200736 : CertTree := (.conflictDup 4 6 7 10)
theorem t200736_ok : checkTreeNode 11 72 13 [7,1,0,4,6,11,9,12,2,3] [] [] t200736 = true := by
  decide +kernel
def t200735 : CertTree := (.conflictDup 0 3 5 7)
theorem t200735_ok : checkTreeNode 11 72 13 [7,1,12,4,6,11,9,0,2,3] [] [] t200735 = true := by
  decide +kernel
def t200734 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200734_ok : checkTreeNode 11 72 13 [7,1,0,4,6,11,9,0,2,3] [12] [] t200734 = true := by
  decide +kernel
def t200733 : CertTree := (.advance 7 9 t216659)
theorem t200733_ok : checkTreeNode 11 72 13 [7,1,0,4,6,9,12,11,2,3] [] [] t200733 = true := by
  dsimp only [t200733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216659_ok]
  decide +kernel
def t200732 : CertTree := (.conflictDup 2 4 7 10)
theorem t200732_ok : checkTreeNode 11 72 13 [7,1,12,4,6,9,0,11,2,3] [] [] t200732 = true := by
  decide +kernel
def t200731 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200731_ok : checkTreeNode 11 72 13 [7,1,0,4,6,9,0,11,2,3] [12] [] t200731 = true := by
  decide +kernel
def t200730 : CertTree := (.branch false t216657 [(2,t216658)])
theorem t200730_ok : checkTreeNode 11 72 13 [7,1,0,4,6,9,11,12,2,3] [] [] t200730 = true := by
  dsimp only [t200730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216657_ok,t216658_ok]
  decide +kernel
def t200729 : CertTree := (.conflictDup 0 3 5 7)
theorem t200729_ok : checkTreeNode 11 72 13 [7,1,12,4,6,9,11,0,2,3] [] [] t200729 = true := by
  decide +kernel
def t200728 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200728_ok : checkTreeNode 11 72 13 [7,1,0,4,6,9,11,0,2,3] [12] [] t200728 = true := by
  decide +kernel
def t200727 : CertTree := (.advance 7 10 t216656)
theorem t200727_ok : checkTreeNode 11 72 13 [6,1,0,4,12,11,9,8,2,3] [] [] t200727 = true := by
  dsimp only [t200727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216656_ok]
  decide +kernel
def t200726 : CertTree := (.conflictDup 1 3 7 10)
theorem t200726_ok : checkTreeNode 11 72 13 [6,1,12,4,0,11,9,8,2,3] [] [] t200726 = true := by
  decide +kernel
def t200725 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200725_ok : checkTreeNode 11 72 13 [6,1,0,4,0,11,9,8,2,3] [12] [] t200725 = true := by
  decide +kernel
def t200724 : CertTree := (.advance 7 10 t216655)
theorem t200724_ok : checkTreeNode 11 72 13 [6,1,0,4,11,12,9,8,2,3] [] [] t200724 = true := by
  dsimp only [t200724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216655_ok]
  decide +kernel
def t200723 : CertTree := (.conflictDup 1 3 7 10)
theorem t200723_ok : checkTreeNode 11 72 13 [6,1,12,4,11,0,9,8,2,3] [] [] t200723 = true := by
  decide +kernel
def t200722 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200722_ok : checkTreeNode 11 72 13 [6,1,0,4,11,0,9,8,2,3] [12] [] t200722 = true := by
  decide +kernel
def t200721 : CertTree := (.conflictDup 4 6 6 9)
theorem t200721_ok : checkTreeNode 11 72 13 [6,1,0,4,12,9,11,8,2,3] [] [] t200721 = true := by
  decide +kernel
def t200720 : CertTree := (.conflictDup 1 3 7 10)
theorem t200720_ok : checkTreeNode 11 72 13 [6,1,12,4,0,9,11,8,2,3] [] [] t200720 = true := by
  decide +kernel
def t200719 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200719_ok : checkTreeNode 11 72 13 [6,1,0,4,0,9,11,8,2,3] [12] [] t200719 = true := by
  decide +kernel
def t200718 : CertTree := (.conflictDup 4 6 6 8)
theorem t200718_ok : checkTreeNode 11 72 13 [6,1,0,4,11,9,12,8,2,3] [] [] t200718 = true := by
  decide +kernel
def t200717 : CertTree := (.conflictDup 1 3 7 10)
theorem t200717_ok : checkTreeNode 11 72 13 [6,1,12,4,11,9,0,8,2,3] [] [] t200717 = true := by
  decide +kernel
def t200716 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200716_ok : checkTreeNode 11 72 13 [6,1,0,4,11,9,0,8,2,3] [12] [] t200716 = true := by
  decide +kernel
def t200715 : CertTree := (.conflictDup 4 6 6 10)
theorem t200715_ok : checkTreeNode 11 72 13 [6,1,0,4,12,10,8,9,2,3] [] [] t200715 = true := by
  decide +kernel
def t200714 : CertTree := (.conflictDup 0 3 6 9)
theorem t200714_ok : checkTreeNode 11 72 13 [6,1,12,4,0,10,8,9,2,3] [] [] t200714 = true := by
  decide +kernel
def t200713 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200713_ok : checkTreeNode 11 72 13 [6,1,0,4,0,10,8,9,2,3] [12] [] t200713 = true := by
  decide +kernel
def t200712 : CertTree := (.branch false t216653 [(7,t216654)])
theorem t200712_ok : checkTreeNode 11 72 13 [6,1,11,4,10,9,8,0,2,3] [] [] t200712 = true := by
  dsimp only [t200712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216653_ok,t216654_ok]
  decide +kernel
def t200711 : CertTree := (.conflictDup 3 6 6 10)
theorem t200711_ok : checkTreeNode 11 72 13 [6,1,0,4,12,8,10,9,2,3] [] [] t200711 = true := by
  decide +kernel
def t200710 : CertTree := (.conflictDup 0 3 6 8)
theorem t200710_ok : checkTreeNode 11 72 13 [6,1,12,4,0,8,10,9,2,3] [] [] t200710 = true := by
  decide +kernel
def t200709 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200709_ok : checkTreeNode 11 72 13 [6,1,0,4,0,8,10,9,2,3] [12] [] t200709 = true := by
  decide +kernel
def t200708 : CertTree := (.branch false t216650 [(2,t216651),(5,t216652)])
theorem t200708_ok : checkTreeNode 11 72 13 [6,1,0,4,8,0,10,9,2,3] [] [] t200708 = true := by
  dsimp only [t200708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216650_ok,t216651_ok,t216652_ok]
  decide +kernel
def t200707 : CertTree := (.branch false t216647 [(2,t216648),(6,t216649)])
theorem t200707_ok : checkTreeNode 11 72 13 [6,1,0,4,8,10,0,9,2,3] [] [] t200707 = true := by
  dsimp only [t200707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216647_ok,t216648_ok,t216649_ok]
  decide +kernel
def t174035 : CertTree := (.conflictDup 5 7 7 9)
theorem t174035_ok : checkTreeNode 11 72 12 [9,1,0,4,8,6,7,11,2,3] [] [] t174035 = true := by
  decide +kernel
def t174034 : CertTree := (.conflictDup 0 3 4 7)
theorem t174034_ok : checkTreeNode 11 72 12 [9,1,11,4,8,6,7,0,2,3] [] [] t174034 = true := by
  decide +kernel
def t174033 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174033_ok : checkTreeNode 11 72 12 [9,1,0,4,8,6,7,0,2,3] [11] [] t174033 = true := by
  decide +kernel
def t174032 : CertTree := (.conflictDup 4 6 7 10)
theorem t174032_ok : checkTreeNode 11 72 12 [8,1,0,4,10,6,7,11,2,3] [] [] t174032 = true := by
  decide +kernel
def t174031 : CertTree := (.conflictDup 1 4 4 6)
theorem t174031_ok : checkTreeNode 11 72 12 [8,1,11,4,10,6,7,0,2,3] [] [] t174031 = true := by
  decide +kernel
def t174030 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174030_ok : checkTreeNode 11 72 12 [8,1,0,4,10,6,7,0,2,3] [11] [] t174030 = true := by
  decide +kernel
def t174029 : CertTree := (.branch false t200758 [(4,t200759),(7,t200760)])
theorem t174029_ok : checkTreeNode 11 72 12 [8,1,10,4,0,6,7,0,2,3] [] [] t174029 = true := by
  dsimp only [t174029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200758_ok,t200759_ok,t200760_ok]
  decide +kernel
def t174028 : CertTree := (.branch false t200755 [(2,t200756),(7,t200757)])
theorem t174028_ok : checkTreeNode 11 72 12 [9,1,0,4,7,6,8,0,2,3] [] [] t174028 = true := by
  dsimp only [t174028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200755_ok,t200756_ok,t200757_ok]
  decide +kernel
def t174027 : CertTree := (.branch false t200752 [(2,t200753),(7,t200754)])
theorem t174027_ok : checkTreeNode 11 72 12 [8,1,0,4,7,6,10,0,2,3] [] [] t174027 = true := by
  dsimp only [t174027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200752_ok,t200753_ok,t200754_ok]
  decide +kernel
def t174026 : CertTree := (.branch false t200749 [(2,t200750),(4,t200751)])
theorem t174026_ok : checkTreeNode 11 72 12 [7,1,0,4,0,6,10,9,2,3] [] [] t174026 = true := by
  dsimp only [t174026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200749_ok,t200750_ok,t200751_ok]
  decide +kernel
def t174025 : CertTree := (.conflictDup 4 6 7 10)
theorem t174025_ok : checkTreeNode 11 72 12 [7,1,0,4,10,6,9,11,2,3] [] [] t174025 = true := by
  decide +kernel
def t174024 : CertTree := (.conflictDup 2 4 5 7)
theorem t174024_ok : checkTreeNode 11 72 12 [7,1,11,4,10,6,9,0,2,3] [] [] t174024 = true := by
  decide +kernel
def t174023 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174023_ok : checkTreeNode 11 72 12 [7,1,0,4,10,6,9,0,2,3] [11] [] t174023 = true := by
  decide +kernel
def t174022 : CertTree := (.conflictDup 5 7 7 10)
theorem t174022_ok : checkTreeNode 11 72 12 [7,1,0,4,9,6,10,11,2,3] [] [] t174022 = true := by
  decide +kernel
def t174021 : CertTree := (.conflictDup 1 4 5 7)
theorem t174021_ok : checkTreeNode 11 72 12 [7,1,11,4,9,6,10,0,2,3] [] [] t174021 = true := by
  decide +kernel
def t174020 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174020_ok : checkTreeNode 11 72 12 [7,1,0,4,9,6,10,0,2,3] [11] [] t174020 = true := by
  decide +kernel
def t174019 : CertTree := (.branch false t200746 [(2,t200747),(5,t200748)])
theorem t174019_ok : checkTreeNode 11 72 12 [8,1,0,4,6,0,7,11,2,3] [] [] t174019 = true := by
  dsimp only [t174019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200746_ok,t200747_ok,t200748_ok]
  decide +kernel
def t174018 : CertTree := (.branch false t200743 [(2,t200744),(7,t200745)])
theorem t174018_ok : checkTreeNode 11 72 12 [8,1,0,4,6,11,7,0,2,3] [] [] t174018 = true := by
  dsimp only [t174018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200743_ok,t200744_ok,t200745_ok]
  decide +kernel
def t174017 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t174017_ok : checkTreeNode 11 72 12 [8,1,11,4,6,0,7,0,2,3] [] [] t174017 = true := by
  decide +kernel
def t174016 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t174016_ok : checkTreeNode 11 72 12 [8,1,0,4,6,0,7,0,2,3] [11] [] t174016 = true := by
  decide +kernel
def t174015 : CertTree := (.conflictDup 4 6 7 9)
theorem t174015_ok : checkTreeNode 11 72 12 [8,1,0,4,6,7,0,11,2,3] [] [] t174015 = true := by
  decide +kernel
def t174014 : CertTree := (.branch false t200740 [(2,t200741),(7,t200742)])
theorem t174014_ok : checkTreeNode 11 72 12 [8,1,0,4,6,7,11,0,2,3] [] [] t174014 = true := by
  dsimp only [t174014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200740_ok,t200741_ok,t200742_ok]
  decide +kernel
def t174013 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t174013_ok : checkTreeNode 11 72 12 [8,1,11,4,6,7,0,0,2,3] [] [] t174013 = true := by
  decide +kernel
def t174012 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t174012_ok : checkTreeNode 11 72 12 [8,1,0,4,6,7,0,0,2,3] [11] [] t174012 = true := by
  decide +kernel
def t174011 : CertTree := (.branch false t200737 [(2,t200738),(5,t200739)])
theorem t174011_ok : checkTreeNode 11 72 12 [7,1,0,4,6,0,9,11,2,3] [] [] t174011 = true := by
  dsimp only [t174011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200737_ok,t200738_ok,t200739_ok]
  decide +kernel
def t174010 : CertTree := (.branch false t200734 [(2,t200735),(7,t200736)])
theorem t174010_ok : checkTreeNode 11 72 12 [7,1,0,4,6,11,9,0,2,3] [] [] t174010 = true := by
  dsimp only [t174010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200734_ok,t200735_ok,t200736_ok]
  decide +kernel
def t174009 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t174009_ok : checkTreeNode 11 72 12 [7,1,11,4,6,0,9,0,2,3] [] [] t174009 = true := by
  decide +kernel
def t174008 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t174008_ok : checkTreeNode 11 72 12 [7,1,0,4,6,0,9,0,2,3] [11] [] t174008 = true := by
  decide +kernel
def t174007 : CertTree := (.branch false t200731 [(2,t200732),(6,t200733)])
theorem t174007_ok : checkTreeNode 11 72 12 [7,1,0,4,6,9,0,11,2,3] [] [] t174007 = true := by
  dsimp only [t174007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200731_ok,t200732_ok,t200733_ok]
  decide +kernel
def t174006 : CertTree := (.branch false t200728 [(2,t200729),(7,t200730)])
theorem t174006_ok : checkTreeNode 11 72 12 [7,1,0,4,6,9,11,0,2,3] [] [] t174006 = true := by
  dsimp only [t174006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200728_ok,t200729_ok,t200730_ok]
  decide +kernel
def t174005 : CertTree := (.conflictDup 2 4 4 6)
theorem t174005_ok : checkTreeNode 11 72 12 [7,1,11,4,6,9,0,0,2,3] [] [] t174005 = true := by
  decide +kernel
def t174004 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t174004_ok : checkTreeNode 11 72 12 [7,1,0,4,6,9,0,0,2,3] [11] [] t174004 = true := by
  decide +kernel
def t174003 : CertTree := (.branch false t200725 [(2,t200726),(4,t200727)])
theorem t174003_ok : checkTreeNode 11 72 12 [6,1,0,4,0,11,9,8,2,3] [] [] t174003 = true := by
  dsimp only [t174003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200725_ok,t200726_ok,t200727_ok]
  decide +kernel
def t174002 : CertTree := (.branch false t200722 [(2,t200723),(5,t200724)])
theorem t174002_ok : checkTreeNode 11 72 12 [6,1,0,4,11,0,9,8,2,3] [] [] t174002 = true := by
  dsimp only [t174002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200722_ok,t200723_ok,t200724_ok]
  decide +kernel
def t174001 : CertTree := (.conflictDup 0 4 6 10)
theorem t174001_ok : checkTreeNode 11 72 12 [6,1,11,4,0,0,9,8,2,3] [] [] t174001 = true := by
  decide +kernel
def t174000 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t174000_ok : checkTreeNode 11 72 12 [6,1,0,4,0,0,9,8,2,3] [11] [] t174000 = true := by
  decide +kernel
def t173999 : CertTree := (.branch false t200719 [(2,t200720),(4,t200721)])
theorem t173999_ok : checkTreeNode 11 72 12 [6,1,0,4,0,9,11,8,2,3] [] [] t173999 = true := by
  dsimp only [t173999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200719_ok,t200720_ok,t200721_ok]
  decide +kernel
def t173998 : CertTree := (.branch false t200716 [(2,t200717),(6,t200718)])
theorem t173998_ok : checkTreeNode 11 72 12 [6,1,0,4,11,9,0,8,2,3] [] [] t173998 = true := by
  dsimp only [t173998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200716_ok,t200717_ok,t200718_ok]
  decide +kernel
def t173997 : CertTree := (.dual 10 [(1,p 0x1520e61a3148),(2,p 0xf1ce61a2948)] [])
theorem t173997_ok : checkTreeNode 11 72 12 [6,1,11,4,0,9,0,8,2,3] [] [] t173997 = true := by
  decide +kernel
def t173996 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173996_ok : checkTreeNode 11 72 12 [6,1,0,4,0,9,0,8,2,3] [11] [] t173996 = true := by
  decide +kernel
def t173995 : CertTree := (.branch false t200713 [(2,t200714),(4,t200715)])
theorem t173995_ok : checkTreeNode 11 72 12 [6,1,0,4,0,10,8,9,2,3] [] [] t173995 = true := by
  dsimp only [t173995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200713_ok,t200714_ok,t200715_ok]
  decide +kernel
def t173994 : CertTree := (.conflictDup 3 5 7 10)
theorem t173994_ok : checkTreeNode 11 72 12 [6,1,0,4,11,9,8,10,2,3] [] [] t173994 = true := by
  decide +kernel
def t173993 : CertTree := (.conflictDup 2 4 7 10)
theorem t173993_ok : checkTreeNode 11 72 12 [6,1,11,4,0,9,8,10,2,3] [] [] t173993 = true := by
  decide +kernel
def t173992 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173992_ok : checkTreeNode 11 72 12 [6,1,0,4,0,9,8,10,2,3] [11] [] t173992 = true := by
  decide +kernel
def t173991 : CertTree := (.conflictDup 4 6 6 8)
theorem t173991_ok : checkTreeNode 11 72 12 [6,1,0,4,10,9,8,11,2,3] [] [] t173991 = true := by
  decide +kernel
def t173990 : CertTree := (.advance 1 3 t200712)
theorem t173990_ok : checkTreeNode 11 72 12 [6,1,11,4,10,9,8,0,2,3] [] [] t173990 = true := by
  dsimp only [t173990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200712_ok]
  decide +kernel
def t173989 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173989_ok : checkTreeNode 11 72 12 [6,1,0,4,10,9,8,0,2,3] [11] [] t173989 = true := by
  decide +kernel
def t173988 : CertTree := (.conflictDup 4 6 6 9)
theorem t173988_ok : checkTreeNode 11 72 12 [6,1,0,4,9,11,8,10,2,3] [] [] t173988 = true := by
  decide +kernel
def t173987 : CertTree := (.conflictDup 2 4 7 10)
theorem t173987_ok : checkTreeNode 11 72 12 [6,1,11,4,9,0,8,10,2,3] [] [] t173987 = true := by
  decide +kernel
def t173986 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173986_ok : checkTreeNode 11 72 12 [6,1,0,4,9,0,8,10,2,3] [11] [] t173986 = true := by
  decide +kernel
def t173985 : CertTree := (.conflictDup 3 5 7 9)
theorem t173985_ok : checkTreeNode 11 72 12 [6,1,0,4,9,10,8,11,2,3] [] [] t173985 = true := by
  decide +kernel
def t173984 : CertTree := (.conflictDup 0 3 5 7)
theorem t173984_ok : checkTreeNode 11 72 12 [6,1,11,4,9,10,8,0,2,3] [] [] t173984 = true := by
  decide +kernel
def t173983 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173983_ok : checkTreeNode 11 72 12 [6,1,0,4,9,10,8,0,2,3] [11] [] t173983 = true := by
  decide +kernel
def t173982 : CertTree := (.branch false t200709 [(2,t200710),(4,t200711)])
theorem t173982_ok : checkTreeNode 11 72 12 [6,1,0,4,0,8,10,9,2,3] [] [] t173982 = true := by
  dsimp only [t173982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200709_ok,t200710_ok,t200711_ok]
  decide +kernel
def t173981 : CertTree := (.conflictDup 3 5 7 10)
theorem t173981_ok : checkTreeNode 11 72 12 [6,1,0,4,11,8,9,10,2,3] [] [] t173981 = true := by
  decide +kernel
def t173980 : CertTree := (.conflictDup 2 4 7 10)
theorem t173980_ok : checkTreeNode 11 72 12 [6,1,11,4,0,8,9,10,2,3] [] [] t173980 = true := by
  decide +kernel
def t173979 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173979_ok : checkTreeNode 11 72 12 [6,1,0,4,0,8,9,10,2,3] [11] [] t173979 = true := by
  decide +kernel
def t173978 : CertTree := (.conflictDup 3 6 6 9)
theorem t173978_ok : checkTreeNode 11 72 12 [6,1,0,4,10,8,9,11,2,3] [] [] t173978 = true := by
  decide +kernel
def t173977 : CertTree := (.conflictDup 0 3 4 6)
theorem t173977_ok : checkTreeNode 11 72 12 [6,1,11,4,10,8,9,0,2,3] [] [] t173977 = true := by
  decide +kernel
def t173976 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173976_ok : checkTreeNode 11 72 12 [6,1,0,4,10,8,9,0,2,3] [11] [] t173976 = true := by
  decide +kernel
def t173975 : CertTree := (.conflictDup 3 6 6 8)
theorem t173975_ok : checkTreeNode 11 72 12 [6,1,0,4,9,8,11,10,2,3] [] [] t173975 = true := by
  decide +kernel
def t173974 : CertTree := (.conflictDup 2 4 7 10)
theorem t173974_ok : checkTreeNode 11 72 12 [6,1,11,4,9,8,0,10,2,3] [] [] t173974 = true := by
  decide +kernel
def t173973 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173973_ok : checkTreeNode 11 72 12 [6,1,0,4,9,8,0,10,2,3] [11] [] t173973 = true := by
  decide +kernel
def t173972 : CertTree := (.conflictDup 3 5 7 9)
theorem t173972_ok : checkTreeNode 11 72 12 [6,1,0,4,9,8,10,11,2,3] [] [] t173972 = true := by
  decide +kernel
def t173971 : CertTree := (.conflictDup 0 3 5 7)
theorem t173971_ok : checkTreeNode 11 72 12 [6,1,11,4,9,8,10,0,2,3] [] [] t173971 = true := by
  decide +kernel
def t173970 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173970_ok : checkTreeNode 11 72 12 [6,1,0,4,9,8,10,0,2,3] [11] [] t173970 = true := by
  decide +kernel
def t173969 : CertTree := (.advance 3 5 t200708)
theorem t173969_ok : checkTreeNode 11 72 12 [6,1,0,4,8,0,10,9,2,3] [] [] t173969 = true := by
  dsimp only [t173969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200708_ok]
  decide +kernel
def t173968 : CertTree := (.advance 3 5 t200707)
theorem t173968_ok : checkTreeNode 11 72 12 [6,1,0,4,8,10,0,9,2,3] [] [] t173968 = true := by
  dsimp only [t173968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200707_ok]
  decide +kernel
def t173967 : CertTree := (.conflictDup 3 6 6 9)
theorem t173967_ok : checkTreeNode 11 72 12 [6,1,0,4,8,10,9,11,2,3] [] [] t173967 = true := by
  decide +kernel
def t173966 : CertTree := (.conflictDup 0 3 4 6)
theorem t173966_ok : checkTreeNode 11 72 12 [6,1,11,4,8,10,9,0,2,3] [] [] t173966 = true := by
  decide +kernel
def t173965 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173965_ok : checkTreeNode 11 72 12 [6,1,0,4,8,10,9,0,2,3] [11] [] t173965 = true := by
  decide +kernel
def t173964 : CertTree := (.conflictDup 3 6 6 8)
theorem t173964_ok : checkTreeNode 11 72 12 [6,1,0,4,8,9,10,11,2,3] [] [] t173964 = true := by
  decide +kernel
def t173963 : CertTree := (.conflictDup 1 3 3 5)
theorem t173963_ok : checkTreeNode 11 72 12 [6,1,11,4,8,9,10,0,2,3] [] [] t173963 = true := by
  decide +kernel
def t173962 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173962_ok : checkTreeNode 11 72 12 [6,1,0,4,8,9,10,0,2,3] [11] [] t173962 = true := by
  decide +kernel
def t139310 : CertTree := (.branch false t174033 [(2,t174034),(7,t174035)])
theorem t139310_ok : checkTreeNode 11 72 11 [9,1,0,4,8,6,7,0,2,3] [] [] t139310 = true := by
  dsimp only [t139310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174033_ok,t174034_ok,t174035_ok]
  decide +kernel
def t139309 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t139309_ok : checkTreeNode 11 72 11 [8,1,0,4,0,6,7,10,2,3] [] [] t139309 = true := by
  decide +kernel
def t139308 : CertTree := (.branch false t174030 [(2,t174031),(7,t174032)])
theorem t139308_ok : checkTreeNode 11 72 11 [8,1,0,4,10,6,7,0,2,3] [] [] t139308 = true := by
  dsimp only [t139308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174030_ok,t174031_ok,t174032_ok]
  decide +kernel
def t139307 : CertTree := (.advance 1 3 t174029)
theorem t139307_ok : checkTreeNode 11 72 11 [8,1,10,4,0,6,7,0,2,3] [] [] t139307 = true := by
  dsimp only [t139307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174029_ok]
  decide +kernel
def t139306 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139306_ok : checkTreeNode 11 72 11 [8,1,0,4,0,6,7,0,2,3] [10] [] t139306 = true := by
  decide +kernel
def t139305 : CertTree := (.advance 3 5 t174028)
theorem t139305_ok : checkTreeNode 11 72 11 [9,1,0,4,7,6,8,0,2,3] [] [] t139305 = true := by
  dsimp only [t139305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174028_ok]
  decide +kernel
def t139304 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4),(1,p 0x39ce)] [])
theorem t139304_ok : checkTreeNode 11 72 11 [8,1,0,4,7,6,0,10,2,3] [] [] t139304 = true := by
  decide +kernel
def t139303 : CertTree := (.advance 3 5 t174027)
theorem t139303_ok : checkTreeNode 11 72 11 [8,1,0,4,7,6,10,0,2,3] [] [] t139303 = true := by
  dsimp only [t139303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174027_ok]
  decide +kernel
def t139302 : CertTree := (.conflictDup 1 3 3 5)
theorem t139302_ok : checkTreeNode 11 72 11 [8,1,10,4,7,6,0,0,2,3] [] [] t139302 = true := by
  decide +kernel
def t139301 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139301_ok : checkTreeNode 11 72 11 [8,1,0,4,7,6,0,0,2,3] [10] [] t139301 = true := by
  decide +kernel
def t139300 : CertTree := (.advance 7 9 t174026)
theorem t139300_ok : checkTreeNode 11 72 11 [7,1,0,4,0,6,10,9,2,3] [] [] t139300 = true := by
  dsimp only [t139300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174026_ok]
  decide +kernel
def t139299 : CertTree := (.conflictDup 3 5 7 10)
theorem t139299_ok : checkTreeNode 11 72 11 [7,1,0,4,10,6,0,9,2,3] [] [] t139299 = true := by
  decide +kernel
def t139298 : CertTree := (.conflictDup 2 4 7 10)
theorem t139298_ok : checkTreeNode 11 72 11 [7,1,10,4,0,6,0,9,2,3] [] [] t139298 = true := by
  decide +kernel
def t139297 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139297_ok : checkTreeNode 11 72 11 [7,1,0,4,0,6,0,9,2,3] [10] [] t139297 = true := by
  decide +kernel
def t139296 : CertTree := (.conflictDup 5 7 7 10)
theorem t139296_ok : checkTreeNode 11 72 11 [7,1,0,4,0,6,9,10,2,3] [] [] t139296 = true := by
  decide +kernel
def t139295 : CertTree := (.branch false t174023 [(2,t174024),(7,t174025)])
theorem t139295_ok : checkTreeNode 11 72 11 [7,1,0,4,10,6,9,0,2,3] [] [] t139295 = true := by
  dsimp only [t139295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174023_ok,t174024_ok,t174025_ok]
  decide +kernel
def t139294 : CertTree := (.conflictDup 1 4 5 7)
theorem t139294_ok : checkTreeNode 11 72 11 [7,1,10,4,0,6,9,0,2,3] [] [] t139294 = true := by
  decide +kernel
def t139293 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139293_ok : checkTreeNode 11 72 11 [7,1,0,4,0,6,9,0,2,3] [10] [] t139293 = true := by
  decide +kernel
def t139292 : CertTree := (.conflictDup 4 6 7 10)
theorem t139292_ok : checkTreeNode 11 72 11 [7,1,0,4,9,6,0,10,2,3] [] [] t139292 = true := by
  decide +kernel
def t139291 : CertTree := (.branch false t174020 [(2,t174021),(7,t174022)])
theorem t139291_ok : checkTreeNode 11 72 11 [7,1,0,4,9,6,10,0,2,3] [] [] t139291 = true := by
  dsimp only [t139291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174020_ok,t174021_ok,t174022_ok]
  decide +kernel
def t139290 : CertTree := (.conflictDup 1 4 4 6)
theorem t139290_ok : checkTreeNode 11 72 11 [7,1,10,4,9,6,0,0,2,3] [] [] t139290 = true := by
  decide +kernel
def t139289 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139289_ok : checkTreeNode 11 72 11 [7,1,0,4,9,6,0,0,2,3] [10] [] t139289 = true := by
  decide +kernel
def t139288 : CertTree := (.branch false t174016 [(2,t174017),(5,t174018),(7,t174019)])
theorem t139288_ok : checkTreeNode 11 72 11 [8,1,0,4,6,0,7,0,2,3] [] [] t139288 = true := by
  dsimp only [t139288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174016_ok,t174017_ok,t174018_ok,t174019_ok]
  decide +kernel
def t139287 : CertTree := (.branch false t174012 [(2,t174013),(6,t174014),(7,t174015)])
theorem t139287_ok : checkTreeNode 11 72 11 [8,1,0,4,6,7,0,0,2,3] [] [] t139287 = true := by
  dsimp only [t139287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174012_ok,t174013_ok,t174014_ok,t174015_ok]
  decide +kernel
def t139286 : CertTree := (.branch false t174008 [(2,t174009),(5,t174010),(7,t174011)])
theorem t139286_ok : checkTreeNode 11 72 11 [7,1,0,4,6,0,9,0,2,3] [] [] t139286 = true := by
  dsimp only [t139286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174008_ok,t174009_ok,t174010_ok,t174011_ok]
  decide +kernel
def t139285 : CertTree := (.branch false t174004 [(2,t174005),(6,t174006),(7,t174007)])
theorem t139285_ok : checkTreeNode 11 72 11 [7,1,0,4,6,9,0,0,2,3] [] [] t139285 = true := by
  dsimp only [t139285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174004_ok,t174005_ok,t174006_ok,t174007_ok]
  decide +kernel
def t139284 : CertTree := (.branch false t174000 [(2,t174001),(4,t174002),(5,t174003)])
theorem t139284_ok : checkTreeNode 11 72 11 [6,1,0,4,0,0,9,8,2,3] [] [] t139284 = true := by
  dsimp only [t139284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174000_ok,t174001_ok,t174002_ok,t174003_ok]
  decide +kernel
def t139283 : CertTree := (.branch false t173996 [(2,t173997),(4,t173998),(6,t173999)])
theorem t139283_ok : checkTreeNode 11 72 11 [6,1,0,4,0,9,0,8,2,3] [] [] t139283 = true := by
  dsimp only [t139283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173996_ok,t173997_ok,t173998_ok,t173999_ok]
  decide +kernel
def t139282 : CertTree := (.advance 7 9 t173995)
theorem t139282_ok : checkTreeNode 11 72 11 [6,1,0,4,0,10,8,9,2,3] [] [] t139282 = true := by
  dsimp only [t139282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173995_ok]
  decide +kernel
def t139281 : CertTree := (.conflictDup 3 5 7 10)
theorem t139281_ok : checkTreeNode 11 72 11 [6,1,0,4,10,0,8,9,2,3] [] [] t139281 = true := by
  decide +kernel
def t139280 : CertTree := (.conflictDup 2 4 7 10)
theorem t139280_ok : checkTreeNode 11 72 11 [6,1,10,4,0,0,8,9,2,3] [] [] t139280 = true := by
  decide +kernel
def t139279 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t139279_ok : checkTreeNode 11 72 11 [6,1,0,4,0,0,8,9,2,3] [10] [] t139279 = true := by
  decide +kernel
def t139278 : CertTree := (.branch false t173992 [(2,t173993),(4,t173994)])
theorem t139278_ok : checkTreeNode 11 72 11 [6,1,0,4,0,9,8,10,2,3] [] [] t139278 = true := by
  dsimp only [t139278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173992_ok,t173993_ok,t173994_ok]
  decide +kernel
def t139277 : CertTree := (.branch false t173989 [(2,t173990),(7,t173991)])
theorem t139277_ok : checkTreeNode 11 72 11 [6,1,0,4,10,9,8,0,2,3] [] [] t139277 = true := by
  dsimp only [t139277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173989_ok,t173990_ok,t173991_ok]
  decide +kernel
def t139276 : CertTree := (.conflictDup 0 3 5 7)
theorem t139276_ok : checkTreeNode 11 72 11 [6,1,10,4,0,9,8,0,2,3] [] [] t139276 = true := by
  decide +kernel
def t139275 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139275_ok : checkTreeNode 11 72 11 [6,1,0,4,0,9,8,0,2,3] [10] [] t139275 = true := by
  decide +kernel
def t139274 : CertTree := (.branch false t173986 [(2,t173987),(5,t173988)])
theorem t139274_ok : checkTreeNode 11 72 11 [6,1,0,4,9,0,8,10,2,3] [] [] t139274 = true := by
  dsimp only [t139274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173986_ok,t173987_ok,t173988_ok]
  decide +kernel
def t139273 : CertTree := (.branch false t173983 [(2,t173984),(7,t173985)])
theorem t139273_ok : checkTreeNode 11 72 11 [6,1,0,4,9,10,8,0,2,3] [] [] t139273 = true := by
  dsimp only [t139273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173983_ok,t173984_ok,t173985_ok]
  decide +kernel
def t139272 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c63143188),(1,p 0x318c)] [])
theorem t139272_ok : checkTreeNode 11 72 11 [6,1,10,4,9,0,8,0,2,3] [] [] t139272 = true := by
  decide +kernel
def t139271 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139271_ok : checkTreeNode 11 72 11 [6,1,0,4,9,0,8,0,2,3] [10] [] t139271 = true := by
  decide +kernel
def t139270 : CertTree := (.advance 7 9 t173982)
theorem t139270_ok : checkTreeNode 11 72 11 [6,1,0,4,0,8,10,9,2,3] [] [] t139270 = true := by
  dsimp only [t139270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173982_ok]
  decide +kernel
def t139269 : CertTree := (.conflictDup 3 5 7 10)
theorem t139269_ok : checkTreeNode 11 72 11 [6,1,0,4,10,8,0,9,2,3] [] [] t139269 = true := by
  decide +kernel
def t139268 : CertTree := (.conflictDup 2 4 7 10)
theorem t139268_ok : checkTreeNode 11 72 11 [6,1,10,4,0,8,0,9,2,3] [] [] t139268 = true := by
  decide +kernel
def t139267 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139267_ok : checkTreeNode 11 72 11 [6,1,0,4,0,8,0,9,2,3] [10] [] t139267 = true := by
  decide +kernel
def t139266 : CertTree := (.branch false t173979 [(2,t173980),(4,t173981)])
theorem t139266_ok : checkTreeNode 11 72 11 [6,1,0,4,0,8,9,10,2,3] [] [] t139266 = true := by
  dsimp only [t139266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173979_ok,t173980_ok,t173981_ok]
  decide +kernel
def t139265 : CertTree := (.branch false t173976 [(2,t173977),(7,t173978)])
theorem t139265_ok : checkTreeNode 11 72 11 [6,1,0,4,10,8,9,0,2,3] [] [] t139265 = true := by
  dsimp only [t139265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173976_ok,t173977_ok,t173978_ok]
  decide +kernel
def t139264 : CertTree := (.conflictDup 0 3 5 7)
theorem t139264_ok : checkTreeNode 11 72 11 [6,1,10,4,0,8,9,0,2,3] [] [] t139264 = true := by
  decide +kernel
def t139263 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139263_ok : checkTreeNode 11 72 11 [6,1,0,4,0,8,9,0,2,3] [10] [] t139263 = true := by
  decide +kernel
def t139262 : CertTree := (.branch false t173973 [(2,t173974),(6,t173975)])
theorem t139262_ok : checkTreeNode 11 72 11 [6,1,0,4,9,8,0,10,2,3] [] [] t139262 = true := by
  dsimp only [t139262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173973_ok,t173974_ok,t173975_ok]
  decide +kernel
def t139261 : CertTree := (.branch false t173970 [(2,t173971),(7,t173972)])
theorem t139261_ok : checkTreeNode 11 72 11 [6,1,0,4,9,8,10,0,2,3] [] [] t139261 = true := by
  dsimp only [t139261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173970_ok,t173971_ok,t173972_ok]
  decide +kernel
def t139260 : CertTree := (.conflictDup 0 3 4 6)
theorem t139260_ok : checkTreeNode 11 72 11 [6,1,10,4,9,8,0,0,2,3] [] [] t139260 = true := by
  decide +kernel
def t139259 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139259_ok : checkTreeNode 11 72 11 [6,1,0,4,9,8,0,0,2,3] [10] [] t139259 = true := by
  decide +kernel
def t139258 : CertTree := (.advance 7 9 t173969)
theorem t139258_ok : checkTreeNode 11 72 11 [6,1,0,4,8,0,10,9,2,3] [] [] t139258 = true := by
  dsimp only [t139258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173969_ok]
  decide +kernel
def t139257 : CertTree := (.advance 7 9 t173968)
theorem t139257_ok : checkTreeNode 11 72 11 [6,1,0,4,8,10,0,9,2,3] [] [] t139257 = true := by
  dsimp only [t139257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173968_ok]
  decide +kernel
def t139256 : CertTree := (.conflictDup 2 4 7 10)
theorem t139256_ok : checkTreeNode 11 72 11 [6,1,10,4,8,0,0,9,2,3] [] [] t139256 = true := by
  decide +kernel
def t139255 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t139255_ok : checkTreeNode 11 72 11 [6,1,0,4,8,0,0,9,2,3] [10] [] t139255 = true := by
  decide +kernel
def t139254 : CertTree := (.conflictDup 3 5 7 9)
theorem t139254_ok : checkTreeNode 11 72 11 [6,1,0,4,8,0,9,10,2,3] [] [] t139254 = true := by
  decide +kernel
def t139253 : CertTree := (.branch false t173965 [(2,t173966),(7,t173967)])
theorem t139253_ok : checkTreeNode 11 72 11 [6,1,0,4,8,10,9,0,2,3] [] [] t139253 = true := by
  dsimp only [t139253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173965_ok,t173966_ok,t173967_ok]
  decide +kernel
def t139252 : CertTree := (.dual 3 [(1,p 0x29081e318a)] [])
theorem t139252_ok : checkTreeNode 11 72 11 [6,1,10,4,8,0,9,0,2,3] [] [] t139252 = true := by
  decide +kernel
def t139251 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139251_ok : checkTreeNode 11 72 11 [6,1,0,4,8,0,9,0,2,3] [10] [] t139251 = true := by
  decide +kernel
def t139250 : CertTree := (.conflictDup 3 5 7 9)
theorem t139250_ok : checkTreeNode 11 72 11 [6,1,0,4,8,9,0,10,2,3] [] [] t139250 = true := by
  decide +kernel
def t139249 : CertTree := (.branch false t173962 [(2,t173963),(7,t173964)])
theorem t139249_ok : checkTreeNode 11 72 11 [6,1,0,4,8,9,10,0,2,3] [] [] t139249 = true := by
  dsimp only [t139249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173962_ok,t173963_ok,t173964_ok]
  decide +kernel
def t139248 : CertTree := (.conflictDup 0 3 4 6)
theorem t139248_ok : checkTreeNode 11 72 11 [6,1,10,4,8,9,0,0,2,3] [] [] t139248 = true := by
  decide +kernel
def t139247 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139247_ok : checkTreeNode 11 72 11 [6,1,0,4,8,9,0,0,2,3] [10] [] t139247 = true := by
  decide +kernel
def t100273 : CertTree := (.conflictDup 4 6 7 10)
theorem t100273_ok : checkTreeNode 11 72 10 [0,1,0,4,8,6,7,9,2,3] [] [] t100273 = true := by
  decide +kernel
def t100272 : CertTree := (.conflictDup 2 4 5 7)
theorem t100272_ok : checkTreeNode 11 72 10 [0,1,9,4,8,6,7,0,2,3] [] [] t100272 = true := by
  decide +kernel
def t100271 : CertTree := (.advance 0 2 t139310)
theorem t100271_ok : checkTreeNode 11 72 10 [9,1,0,4,8,6,7,0,2,3] [] [] t100271 = true := by
  dsimp only [t100271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139310_ok]
  decide +kernel
def t100270 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t100270_ok : checkTreeNode 11 72 10 [0,1,0,4,8,6,7,0,2,3] [9] [] t100270 = true := by
  decide +kernel
def t100269 : CertTree := (.branch false t139306 [(2,t139307),(4,t139308),(7,t139309)])
theorem t100269_ok : checkTreeNode 11 72 10 [8,1,0,4,0,6,7,0,2,3] [] [] t100269 = true := by
  dsimp only [t100269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139306_ok,t139307_ok,t139308_ok,t139309_ok]
  decide +kernel
def t100268 : CertTree := (.conflictDup 5 7 7 10)
theorem t100268_ok : checkTreeNode 11 72 10 [0,1,0,4,7,6,8,9,2,3] [] [] t100268 = true := by
  decide +kernel
def t100267 : CertTree := (.conflictDup 1 4 5 7)
theorem t100267_ok : checkTreeNode 11 72 10 [0,1,9,4,7,6,8,0,2,3] [] [] t100267 = true := by
  decide +kernel
def t100266 : CertTree := (.advance 0 2 t139305)
theorem t100266_ok : checkTreeNode 11 72 10 [9,1,0,4,7,6,8,0,2,3] [] [] t100266 = true := by
  dsimp only [t100266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139305_ok]
  decide +kernel
def t100265 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t100265_ok : checkTreeNode 11 72 10 [0,1,0,4,7,6,8,0,2,3] [9] [] t100265 = true := by
  decide +kernel
def t100264 : CertTree := (.branch false t139301 [(2,t139302),(6,t139303),(7,t139304)])
theorem t100264_ok : checkTreeNode 11 72 10 [8,1,0,4,7,6,0,0,2,3] [] [] t100264 = true := by
  dsimp only [t100264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139301_ok,t139302_ok,t139303_ok,t139304_ok]
  decide +kernel
def t100263 : CertTree := (.branch false t139297 [(2,t139298),(4,t139299),(6,t139300)])
theorem t100263_ok : checkTreeNode 11 72 10 [7,1,0,4,0,6,0,9,2,3] [] [] t100263 = true := by
  dsimp only [t100263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139297_ok,t139298_ok,t139299_ok,t139300_ok]
  decide +kernel
def t100262 : CertTree := (.branch false t139293 [(2,t139294),(4,t139295),(7,t139296)])
theorem t100262_ok : checkTreeNode 11 72 10 [7,1,0,4,0,6,9,0,2,3] [] [] t100262 = true := by
  dsimp only [t100262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139293_ok,t139294_ok,t139295_ok,t139296_ok]
  decide +kernel
def t100261 : CertTree := (.branch false t139289 [(2,t139290),(6,t139291),(7,t139292)])
theorem t100261_ok : checkTreeNode 11 72 10 [7,1,0,4,9,6,0,0,2,3] [] [] t100261 = true := by
  dsimp only [t100261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139289_ok,t139290_ok,t139291_ok,t139292_ok]
  decide +kernel
def t100260 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t100260_ok : checkTreeNode 11 72 10 [7,1,9,4,0,6,0,0,2,3] [] [] t100260 = true := by
  decide +kernel
def t100259 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100259_ok : checkTreeNode 11 72 10 [7,1,0,4,0,6,0,0,2,3] [9] [] t100259 = true := by
  decide +kernel
def t100258 : CertTree := (.advance 3 5 t139288)
theorem t100258_ok : checkTreeNode 11 72 10 [8,1,0,4,6,0,7,0,2,3] [] [] t100258 = true := by
  dsimp only [t100258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139288_ok]
  decide +kernel
def t100257 : CertTree := (.advance 3 5 t139287)
theorem t100257_ok : checkTreeNode 11 72 10 [8,1,0,4,6,7,0,0,2,3] [] [] t100257 = true := by
  dsimp only [t100257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139287_ok]
  decide +kernel
def t100256 : CertTree := (.dual 2 [(1,p 0xf18c60e18c4),(1,p 0x1e318c)] [])
theorem t100256_ok : checkTreeNode 11 72 10 [7,1,0,4,6,0,0,9,2,3] [] [] t100256 = true := by
  decide +kernel
def t100255 : CertTree := (.advance 3 5 t139286)
theorem t100255_ok : checkTreeNode 11 72 10 [7,1,0,4,6,0,9,0,2,3] [] [] t100255 = true := by
  dsimp only [t100255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139286_ok]
  decide +kernel
def t100254 : CertTree := (.advance 3 5 t139285)
theorem t100254_ok : checkTreeNode 11 72 10 [7,1,0,4,6,9,0,0,2,3] [] [] t100254 = true := by
  dsimp only [t100254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139285_ok]
  decide +kernel
def t100253 : CertTree := (.conflictDup 1 3 3 5)
theorem t100253_ok : checkTreeNode 11 72 10 [7,1,9,4,6,0,0,0,2,3] [] [] t100253 = true := by
  decide +kernel
def t100252 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t100252_ok : checkTreeNode 11 72 10 [7,1,0,4,6,0,0,0,2,3] [9] [] t100252 = true := by
  decide +kernel
def t100251 : CertTree := (.advance 7 9 t139284)
theorem t100251_ok : checkTreeNode 11 72 10 [6,1,0,4,0,0,9,8,2,3] [] [] t100251 = true := by
  dsimp only [t100251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139284_ok]
  decide +kernel
def t100250 : CertTree := (.advance 7 9 t139283)
theorem t100250_ok : checkTreeNode 11 72 10 [6,1,0,4,0,9,0,8,2,3] [] [] t100250 = true := by
  dsimp only [t100250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139283_ok]
  decide +kernel
def t100249 : CertTree := (.conflictDup 3 5 7 10)
theorem t100249_ok : checkTreeNode 11 72 10 [6,1,0,4,9,0,0,8,2,3] [] [] t100249 = true := by
  decide +kernel
def t100248 : CertTree := (.conflictDup 2 4 7 10)
theorem t100248_ok : checkTreeNode 11 72 10 [6,1,9,4,0,0,0,8,2,3] [] [] t100248 = true := by
  decide +kernel
def t100247 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t100247_ok : checkTreeNode 11 72 10 [6,1,0,4,0,0,0,8,2,3] [9] [] t100247 = true := by
  decide +kernel
def t100246 : CertTree := (.branch false t139279 [(2,t139280),(4,t139281),(5,t139282)])
theorem t100246_ok : checkTreeNode 11 72 10 [6,1,0,4,0,0,8,9,2,3] [] [] t100246 = true := by
  dsimp only [t100246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139279_ok,t139280_ok,t139281_ok,t139282_ok]
  decide +kernel
def t100245 : CertTree := (.branch false t139275 [(2,t139276),(4,t139277),(7,t139278)])
theorem t100245_ok : checkTreeNode 11 72 10 [6,1,0,4,0,9,8,0,2,3] [] [] t100245 = true := by
  dsimp only [t100245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139275_ok,t139276_ok,t139277_ok,t139278_ok]
  decide +kernel
def t100244 : CertTree := (.branch false t139271 [(2,t139272),(5,t139273),(7,t139274)])
theorem t100244_ok : checkTreeNode 11 72 10 [6,1,0,4,9,0,8,0,2,3] [] [] t100244 = true := by
  dsimp only [t100244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139271_ok,t139272_ok,t139273_ok,t139274_ok]
  decide +kernel
def t100243 : CertTree := (.dual 5 [(1,p 0x54941c79a2948),(2,p 0x1a294a)] [])
theorem t100243_ok : checkTreeNode 11 72 10 [6,1,9,4,0,0,8,0,2,3] [] [] t100243 = true := by
  decide +kernel
def t100242 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t100242_ok : checkTreeNode 11 72 10 [6,1,0,4,0,0,8,0,2,3] [9] [] t100242 = true := by
  decide +kernel
def t100241 : CertTree := (.branch false t139267 [(2,t139268),(4,t139269),(6,t139270)])
theorem t100241_ok : checkTreeNode 11 72 10 [6,1,0,4,0,8,0,9,2,3] [] [] t100241 = true := by
  dsimp only [t100241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139267_ok,t139268_ok,t139269_ok,t139270_ok]
  decide +kernel
def t100240 : CertTree := (.branch false t139263 [(2,t139264),(4,t139265),(7,t139266)])
theorem t100240_ok : checkTreeNode 11 72 10 [6,1,0,4,0,8,9,0,2,3] [] [] t100240 = true := by
  dsimp only [t100240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139263_ok,t139264_ok,t139265_ok,t139266_ok]
  decide +kernel
def t100239 : CertTree := (.branch false t139259 [(2,t139260),(6,t139261),(7,t139262)])
theorem t100239_ok : checkTreeNode 11 72 10 [6,1,0,4,9,8,0,0,2,3] [] [] t100239 = true := by
  dsimp only [t100239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139259_ok,t139260_ok,t139261_ok,t139262_ok]
  decide +kernel
def t100238 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t100238_ok : checkTreeNode 11 72 10 [6,1,9,4,0,8,0,0,2,3] [] [] t100238 = true := by
  decide +kernel
def t100237 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100237_ok : checkTreeNode 11 72 10 [6,1,0,4,0,8,0,0,2,3] [9] [] t100237 = true := by
  decide +kernel
def t100236 : CertTree := (.branch false t139255 [(2,t139256),(5,t139257),(6,t139258)])
theorem t100236_ok : checkTreeNode 11 72 10 [6,1,0,4,8,0,0,9,2,3] [] [] t100236 = true := by
  dsimp only [t100236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139255_ok,t139256_ok,t139257_ok,t139258_ok]
  decide +kernel
def t100235 : CertTree := (.branch false t139251 [(2,t139252),(5,t139253),(7,t139254)])
theorem t100235_ok : checkTreeNode 11 72 10 [6,1,0,4,8,0,9,0,2,3] [] [] t100235 = true := by
  dsimp only [t100235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139251_ok,t139252_ok,t139253_ok,t139254_ok]
  decide +kernel
def t100234 : CertTree := (.branch false t139247 [(2,t139248),(6,t139249),(7,t139250)])
theorem t100234_ok : checkTreeNode 11 72 10 [6,1,0,4,8,9,0,0,2,3] [] [] t100234 = true := by
  dsimp only [t100234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139247_ok,t139248_ok,t139249_ok,t139250_ok]
  decide +kernel
def t100233 : CertTree := (.dual 4 [(1,p 0x5513c63143188),(1,p 0x39ce)] [])
theorem t100233_ok : checkTreeNode 11 72 10 [6,1,9,4,8,0,0,0,2,3] [] [] t100233 = true := by
  decide +kernel
def t100232 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t100232_ok : checkTreeNode 11 72 10 [6,1,0,4,8,0,0,0,2,3] [9] [] t100232 = true := by
  decide +kernel
def t61900 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t61900_ok : checkTreeNode 11 72 9 [0,1,0,4,0,6,8,7,2,3] [] [] t61900 = true := by
  decide +kernel
def t61899 : CertTree := (.conflictDup 3 5 7 10)
theorem t61899_ok : checkTreeNode 11 72 9 [0,1,0,4,8,6,0,7,2,3] [] [] t61899 = true := by
  decide +kernel
def t61898 : CertTree := (.conflictDup 2 4 7 10)
theorem t61898_ok : checkTreeNode 11 72 9 [0,1,8,4,0,6,0,7,2,3] [] [] t61898 = true := by
  decide +kernel
def t61897 : CertTree := (.conflictDup 0 2 7 9)
theorem t61897_ok : checkTreeNode 11 72 9 [8,1,0,4,0,6,0,7,2,3] [] [] t61897 = true := by
  decide +kernel
def t61896 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t61896_ok : checkTreeNode 11 72 9 [0,1,0,4,0,6,0,7,2,3] [8] [] t61896 = true := by
  decide +kernel
def t61895 : CertTree := (.conflictDup 5 7 7 10)
theorem t61895_ok : checkTreeNode 11 72 9 [0,1,0,4,0,6,7,8,2,3] [] [] t61895 = true := by
  decide +kernel
def t61894 : CertTree := (.branch false t100270 [(0,t100271),(2,t100272),(7,t100273)])
theorem t61894_ok : checkTreeNode 11 72 9 [0,1,0,4,8,6,7,0,2,3] [] [] t61894 = true := by
  dsimp only [t61894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100270_ok,t100271_ok,t100272_ok,t100273_ok]
  decide +kernel
def t61893 : CertTree := (.conflictDup 1 4 5 7)
theorem t61893_ok : checkTreeNode 11 72 9 [0,1,8,4,0,6,7,0,2,3] [] [] t61893 = true := by
  decide +kernel
def t61892 : CertTree := (.advance 0 2 t100269)
theorem t61892_ok : checkTreeNode 11 72 9 [8,1,0,4,0,6,7,0,2,3] [] [] t61892 = true := by
  dsimp only [t61892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100269_ok]
  decide +kernel
def t61891 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t61891_ok : checkTreeNode 11 72 9 [0,1,0,4,0,6,7,0,2,3] [8] [] t61891 = true := by
  decide +kernel
def t61890 : CertTree := (.conflictDup 4 6 7 10)
theorem t61890_ok : checkTreeNode 11 72 9 [0,1,0,4,7,6,0,8,2,3] [] [] t61890 = true := by
  decide +kernel
def t61889 : CertTree := (.branch false t100265 [(0,t100266),(2,t100267),(7,t100268)])
theorem t61889_ok : checkTreeNode 11 72 9 [0,1,0,4,7,6,8,0,2,3] [] [] t61889 = true := by
  dsimp only [t61889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100265_ok,t100266_ok,t100267_ok,t100268_ok]
  decide +kernel
def t61888 : CertTree := (.conflictDup 1 4 4 6)
theorem t61888_ok : checkTreeNode 11 72 9 [0,1,8,4,7,6,0,0,2,3] [] [] t61888 = true := by
  decide +kernel
def t61887 : CertTree := (.advance 0 2 t100264)
theorem t61887_ok : checkTreeNode 11 72 9 [8,1,0,4,7,6,0,0,2,3] [] [] t61887 = true := by
  dsimp only [t61887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100264_ok]
  decide +kernel
def t61886 : CertTree := (.dual 30 [(1,p 0x55528e610728739068a310b),(2,p 0x2aa9073073945883109),(2,p 0x153c73983863107),(1,p 0xe7385),(9,p 0x3)] [])
theorem t61886_ok : checkTreeNode 11 72 9 [0,1,0,4,7,6,0,0,2,3] [8] [] t61886 = true := by
  decide +kernel
def t61885 : CertTree := (.branch false t100259 [(2,t100260),(4,t100261),(6,t100262),(7,t100263)])
theorem t61885_ok : checkTreeNode 11 72 9 [7,1,0,4,0,6,0,0,2,3] [] [] t61885 = true := by
  dsimp only [t61885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100259_ok,t100260_ok,t100261_ok,t100262_ok,t100263_ok]
  decide +kernel
def t61884 : CertTree := (.conflictDup 3 5 7 9)
theorem t61884_ok : checkTreeNode 11 72 9 [0,1,0,4,6,0,7,8,2,3] [] [] t61884 = true := by
  decide +kernel
def t61883 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t61883_ok : checkTreeNode 11 72 9 [0,1,0,4,6,8,7,0,2,3] [] [] t61883 = true := by
  decide +kernel
def t61882 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t61882_ok : checkTreeNode 11 72 9 [0,1,8,4,6,0,7,0,2,3] [] [] t61882 = true := by
  decide +kernel
def t61881 : CertTree := (.advance 0 2 t100258)
theorem t61881_ok : checkTreeNode 11 72 9 [8,1,0,4,6,0,7,0,2,3] [] [] t61881 = true := by
  dsimp only [t61881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100258_ok]
  decide +kernel
def t61880 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t61880_ok : checkTreeNode 11 72 9 [0,1,0,4,6,0,7,0,2,3] [8] [] t61880 = true := by
  decide +kernel
def t61879 : CertTree := (.conflictDup 4 6 7 10)
theorem t61879_ok : checkTreeNode 11 72 9 [0,1,0,4,6,7,0,8,2,3] [] [] t61879 = true := by
  decide +kernel
def t61878 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t61878_ok : checkTreeNode 11 72 9 [0,1,0,4,6,7,8,0,2,3] [] [] t61878 = true := by
  decide +kernel
def t61877 : CertTree := (.conflictDup 1 4 4 6)
theorem t61877_ok : checkTreeNode 11 72 9 [0,1,8,4,6,7,0,0,2,3] [] [] t61877 = true := by
  decide +kernel
def t61876 : CertTree := (.advance 0 2 t100257)
theorem t61876_ok : checkTreeNode 11 72 9 [8,1,0,4,6,7,0,0,2,3] [] [] t61876 = true := by
  dsimp only [t61876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100257_ok]
  decide +kernel
def t61875 : CertTree := (.dual 30 [(1,p 0x55528e610728739068a310b),(2,p 0x2aa9073073945883109),(2,p 0x153c73983863107),(1,p 0xe7385),(9,p 0x3)] [])
theorem t61875_ok : checkTreeNode 11 72 9 [0,1,0,4,6,7,0,0,2,3] [8] [] t61875 = true := by
  decide +kernel
def t61874 : CertTree := (.branch false t100252 [(2,t100253),(5,t100254),(6,t100255),(7,t100256)])
theorem t61874_ok : checkTreeNode 11 72 9 [7,1,0,4,6,0,0,0,2,3] [] [] t61874 = true := by
  dsimp only [t61874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100252_ok,t100253_ok,t100254_ok,t100255_ok,t100256_ok]
  decide +kernel
def t61873 : CertTree := (.branch false t100247 [(2,t100248),(4,t100249),(5,t100250),(6,t100251)])
theorem t61873_ok : checkTreeNode 11 72 9 [6,1,0,4,0,0,0,8,2,3] [] [] t61873 = true := by
  dsimp only [t61873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100247_ok,t100248_ok,t100249_ok,t100250_ok,t100251_ok]
  decide +kernel
def t61872 : CertTree := (.branch false t100242 [(2,t100243),(4,t100244),(5,t100245),(7,t100246)])
theorem t61872_ok : checkTreeNode 11 72 9 [6,1,0,4,0,0,8,0,2,3] [] [] t61872 = true := by
  dsimp only [t61872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100242_ok,t100243_ok,t100244_ok,t100245_ok,t100246_ok]
  decide +kernel
def t61871 : CertTree := (.branch false t100237 [(2,t100238),(4,t100239),(6,t100240),(7,t100241)])
theorem t61871_ok : checkTreeNode 11 72 9 [6,1,0,4,0,8,0,0,2,3] [] [] t61871 = true := by
  dsimp only [t61871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100237_ok,t100238_ok,t100239_ok,t100240_ok,t100241_ok]
  decide +kernel
def t61870 : CertTree := (.branch false t100232 [(2,t100233),(5,t100234),(6,t100235),(7,t100236)])
theorem t61870_ok : checkTreeNode 11 72 9 [6,1,0,4,8,0,0,0,2,3] [] [] t61870 = true := by
  dsimp only [t61870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100232_ok,t100233_ok,t100234_ok,t100235_ok,t100236_ok]
  decide +kernel
def t61869 : CertTree := (.dual 8 [(1,p 0x1544f3452902946),(1,p 0x2289e314a),(2,p 0x2279a294a)] [])
theorem t61869_ok : checkTreeNode 11 72 9 [6,1,8,4,0,0,0,0,2,3] [] [] t61869 = true := by
  decide +kernel
def t61868 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t61868_ok : checkTreeNode 11 72 9 [6,1,0,4,0,0,0,0,2,3] [8] [] t61868 = true := by
  decide +kernel
def t31681 : CertTree := (.branch false t61896 [(0,t61897),(2,t61898),(4,t61899),(6,t61900)])
theorem t31681_ok : checkTreeNode 11 72 8 [0,1,0,4,0,6,0,7,2,3] [] [] t31681 = true := by
  dsimp only [t31681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61896_ok,t61897_ok,t61898_ok,t61899_ok,t61900_ok]
  decide +kernel
def t31680 : CertTree := (.branch false t61891 [(0,t61892),(2,t61893),(4,t61894),(7,t61895)])
theorem t31680_ok : checkTreeNode 11 72 8 [0,1,0,4,0,6,7,0,2,3] [] [] t31680 = true := by
  dsimp only [t31680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61891_ok,t61892_ok,t61893_ok,t61894_ok,t61895_ok]
  decide +kernel
def t31679 : CertTree := (.branch false t61886 [(0,t61887),(2,t61888),(6,t61889),(7,t61890)])
theorem t31679_ok : checkTreeNode 11 72 8 [0,1,0,4,7,6,0,0,2,3] [] [] t31679 = true := by
  dsimp only [t31679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61886_ok,t61887_ok,t61888_ok,t61889_ok,t61890_ok]
  decide +kernel
def t31678 : CertTree := (.dual 3 [(1,p 0x153c739868a5207)] [])
theorem t31678_ok : checkTreeNode 11 72 8 [0,1,7,4,0,6,0,0,2,3] [] [] t31678 = true := by
  decide +kernel
def t31677 : CertTree := (.advance 0 2 t61885)
theorem t31677_ok : checkTreeNode 11 72 8 [7,1,0,4,0,6,0,0,2,3] [] [] t31677 = true := by
  dsimp only [t31677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61885_ok]
  decide +kernel
def t31676 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t31676_ok : checkTreeNode 11 72 8 [0,1,0,4,0,6,0,0,2,3] [7] [] t31676 = true := by
  decide +kernel
def t31675 : CertTree := (.dual 5000 [(145,p 0x2aa90628731068a310b),(507,p 0x2678c628631058a3107),(1377,p 0x78c6305)] [])
theorem t31675_ok : checkTreeNode 11 72 8 [0,1,0,4,6,0,0,7,2,3] [] [] t31675 = true := by
  decide +kernel
def t31674 : CertTree := (.branch false t61880 [(0,t61881),(2,t61882),(5,t61883),(7,t61884)])
theorem t31674_ok : checkTreeNode 11 72 8 [0,1,0,4,6,0,7,0,2,3] [] [] t31674 = true := by
  dsimp only [t31674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61880_ok,t61881_ok,t61882_ok,t61883_ok,t61884_ok]
  decide +kernel
def t31673 : CertTree := (.branch false t61875 [(0,t61876),(2,t61877),(6,t61878),(7,t61879)])
theorem t31673_ok : checkTreeNode 11 72 8 [0,1,0,4,6,7,0,0,2,3] [] [] t31673 = true := by
  dsimp only [t31673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61875_ok,t61876_ok,t61877_ok,t61878_ok,t61879_ok]
  decide +kernel
def t31672 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t31672_ok : checkTreeNode 11 72 8 [0,1,7,4,6,0,0,0,2,3] [] [] t31672 = true := by
  decide +kernel
def t31671 : CertTree := (.advance 0 2 t61874)
theorem t31671_ok : checkTreeNode 11 72 8 [7,1,0,4,6,0,0,0,2,3] [] [] t31671 = true := by
  dsimp only [t31671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61874_ok]
  decide +kernel
def t31670 : CertTree := (.dual 30 [(1,p 0xaaaa90628731068a310b),(2,p 0xaaa88e62863105883109),(2,p 0x54f3c63143863107),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t31670_ok : checkTreeNode 11 72 8 [0,1,0,4,6,0,0,0,2,3] [7] [] t31670 = true := by
  decide +kernel
def t31669 : CertTree := (.branch false t61868 [(2,t61869),(4,t61870),(5,t61871),(6,t61872),(7,t61873)])
theorem t31669_ok : checkTreeNode 11 72 8 [6,1,0,4,0,0,0,0,2,3] [] [] t31669 = true := by
  dsimp only [t31669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61868_ok,t61869_ok,t61870_ok,t61871_ok,t61872_ok,t61873_ok]
  decide +kernel
def t13292 : CertTree := (.branch false t31676 [(0,t31677),(2,t31678),(4,t31679),(6,t31680),(7,t31681)])
theorem t13292_ok : checkTreeNode 11 72 7 [0,1,0,4,0,6,0,0,2,3] [] [] t13292 = true := by
  dsimp only [t13292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31676_ok,t31677_ok,t31678_ok,t31679_ok,t31680_ok,t31681_ok]
  decide +kernel
def t13291 : CertTree := (.branch false t31670 [(0,t31671),(2,t31672),(5,t31673),(6,t31674),(7,t31675)])
theorem t13291_ok : checkTreeNode 11 72 7 [0,1,0,4,6,0,0,0,2,3] [] [] t13291 = true := by
  dsimp only [t13291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31670_ok,t31671_ok,t31672_ok,t31673_ok,t31674_ok,t31675_ok]
  decide +kernel
def t13290 : CertTree := (.dual 10000 [(294,p 0xaaa79e294814a30a5109),(1471,p 0x2a89e78a5207),(588,p 0xa9e78c5287),(294,p 0x99e68a5287),(882,p 0x1e68a5285)] [])
theorem t13290_ok : checkTreeNode 11 72 7 [0,1,6,4,0,0,0,0,2,3] [] [] t13290 = true := by
  decide +kernel
def t13289 : CertTree := (.advance 0 2 t31669)
theorem t13289_ok : checkTreeNode 11 72 7 [6,1,0,4,0,0,0,0,2,3] [] [] t13289 = true := by
  dsimp only [t13289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31669_ok]
  decide +kernel
end Pure11L72
