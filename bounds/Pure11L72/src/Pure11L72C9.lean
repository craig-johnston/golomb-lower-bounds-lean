import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t216247 : CertTree := (.conflictDup 5 7 7 9)
theorem t216247_ok : checkTreeNode 11 72 14 [5,1,0,3,9,13,2,8,7,4] [] [] t216247 = true := by
  decide +kernel
def t216246 : CertTree := (.conflictDup 0 3 7 10)
theorem t216246_ok : checkTreeNode 11 72 14 [5,1,13,3,9,0,2,8,7,4] [] [] t216246 = true := by
  decide +kernel
def t216245 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216245_ok : checkTreeNode 11 72 14 [5,1,0,3,9,0,2,8,7,4] [13] [] t216245 = true := by
  decide +kernel
def t216244 : CertTree := (.conflictDup 3 6 7 9)
theorem t216244_ok : checkTreeNode 11 72 14 [5,1,0,3,9,8,2,13,7,4] [] [] t216244 = true := by
  decide +kernel
def t216243 : CertTree := (.conflictDup 0 3 4 7)
theorem t216243_ok : checkTreeNode 11 72 14 [5,1,13,3,9,8,2,0,7,4] [] [] t216243 = true := by
  decide +kernel
def t216242 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216242_ok : checkTreeNode 11 72 14 [5,1,0,3,9,8,2,0,7,4] [13] [] t216242 = true := by
  decide +kernel
def t199856 : CertTree := (.branch false t216245 [(2,t216246),(5,t216247)])
theorem t199856_ok : checkTreeNode 11 72 13 [5,1,0,3,9,0,2,8,7,4] [] [] t199856 = true := by
  dsimp only [t199856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216245_ok,t216246_ok,t216247_ok]
  decide +kernel
def t199855 : CertTree := (.branch false t216242 [(2,t216243),(7,t216244)])
theorem t199855_ok : checkTreeNode 11 72 13 [5,1,0,3,9,8,2,0,7,4] [] [] t199855 = true := by
  dsimp only [t199855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216242_ok,t216243_ok,t216244_ok]
  decide +kernel
def t172697 : CertTree := (.advance 3 5 t199856)
theorem t172697_ok : checkTreeNode 11 72 12 [5,1,0,3,9,0,2,8,7,4] [] [] t172697 = true := by
  dsimp only [t172697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199856_ok]
  decide +kernel
def t172696 : CertTree := (.advance 3 5 t199855)
theorem t172696_ok : checkTreeNode 11 72 12 [5,1,0,3,9,8,2,0,7,4] [] [] t172696 = true := by
  dsimp only [t172696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199855_ok]
  decide +kernel
def t172695 : CertTree := (.conflictDup 4 6 6 10)
theorem t172695_ok : checkTreeNode 11 72 12 [5,1,0,3,10,11,2,7,8,4] [] [] t172695 = true := by
  decide +kernel
def t172694 : CertTree := (.conflictDup 1 3 8 10)
theorem t172694_ok : checkTreeNode 11 72 12 [5,1,11,3,10,0,2,7,8,4] [] [] t172694 = true := by
  decide +kernel
def t172693 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172693_ok : checkTreeNode 11 72 12 [5,1,0,3,10,0,2,7,8,4] [11] [] t172693 = true := by
  decide +kernel
def t172692 : CertTree := (.conflictDup 4 7 7 9)
theorem t172692_ok : checkTreeNode 11 72 12 [5,1,0,3,10,7,2,11,8,4] [] [] t172692 = true := by
  decide +kernel
def t172691 : CertTree := (.conflictDup 1 3 8 10)
theorem t172691_ok : checkTreeNode 11 72 12 [5,1,11,3,10,7,2,0,8,4] [] [] t172691 = true := by
  decide +kernel
def t172690 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172690_ok : checkTreeNode 11 72 12 [5,1,0,3,10,7,2,0,8,4] [11] [] t172690 = true := by
  decide +kernel
def t137683 : CertTree := (.advance 8 10 t172697)
theorem t137683_ok : checkTreeNode 11 72 11 [5,1,0,3,9,0,2,8,7,4] [] [] t137683 = true := by
  dsimp only [t137683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172697_ok]
  decide +kernel
def t137682 : CertTree := (.advance 8 10 t172696)
theorem t137682_ok : checkTreeNode 11 72 11 [5,1,0,3,9,8,2,0,7,4] [] [] t137682 = true := by
  dsimp only [t137682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172696_ok]
  decide +kernel
def t137681 : CertTree := (.conflictDup 5 7 8 10)
theorem t137681_ok : checkTreeNode 11 72 11 [5,1,0,3,0,10,2,7,8,4] [] [] t137681 = true := by
  decide +kernel
def t137680 : CertTree := (.branch false t172693 [(2,t172694),(5,t172695)])
theorem t137680_ok : checkTreeNode 11 72 11 [5,1,0,3,10,0,2,7,8,4] [] [] t137680 = true := by
  dsimp only [t137680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172693_ok,t172694_ok,t172695_ok]
  decide +kernel
def t137679 : CertTree := (.conflictDup 0 4 7 10)
theorem t137679_ok : checkTreeNode 11 72 11 [5,1,10,3,0,0,2,7,8,4] [] [] t137679 = true := by
  decide +kernel
def t137678 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137678_ok : checkTreeNode 11 72 11 [5,1,0,3,0,0,2,7,8,4] [10] [] t137678 = true := by
  decide +kernel
def t137677 : CertTree := (.conflictDup 6 8 8 10)
theorem t137677_ok : checkTreeNode 11 72 11 [5,1,0,3,0,7,2,10,8,4] [] [] t137677 = true := by
  decide +kernel
def t137676 : CertTree := (.branch false t172690 [(2,t172691),(7,t172692)])
theorem t137676_ok : checkTreeNode 11 72 11 [5,1,0,3,10,7,2,0,8,4] [] [] t137676 = true := by
  dsimp only [t137676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172690_ok,t172691_ok,t172692_ok]
  decide +kernel
def t137675 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t137675_ok : checkTreeNode 11 72 11 [5,1,10,3,0,7,2,0,8,4] [] [] t137675 = true := by
  decide +kernel
def t137674 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137674_ok : checkTreeNode 11 72 11 [5,1,0,3,0,7,2,0,8,4] [10] [] t137674 = true := by
  decide +kernel
def t98868 : CertTree := (.conflictDup 5 7 8 10)
theorem t98868_ok : checkTreeNode 11 72 10 [5,1,0,3,0,9,2,8,7,4] [] [] t98868 = true := by
  decide +kernel
def t98867 : CertTree := (.advance 6 8 t137683)
theorem t98867_ok : checkTreeNode 11 72 10 [5,1,0,3,9,0,2,8,7,4] [] [] t98867 = true := by
  dsimp only [t98867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137683_ok]
  decide +kernel
def t98866 : CertTree := (.conflictDup 0 3 7 9)
theorem t98866_ok : checkTreeNode 11 72 10 [5,1,9,3,0,0,2,8,7,4] [] [] t98866 = true := by
  decide +kernel
def t98865 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t98865_ok : checkTreeNode 11 72 10 [5,1,0,3,0,0,2,8,7,4] [9] [] t98865 = true := by
  decide +kernel
def t98864 : CertTree := (.conflictDup 6 8 8 10)
theorem t98864_ok : checkTreeNode 11 72 10 [5,1,0,3,0,8,2,9,7,4] [] [] t98864 = true := by
  decide +kernel
def t98863 : CertTree := (.advance 5 7 t137682)
theorem t98863_ok : checkTreeNode 11 72 10 [5,1,0,3,9,8,2,0,7,4] [] [] t98863 = true := by
  dsimp only [t98863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137682_ok]
  decide +kernel
def t98862 : CertTree := (.conflictDup 1 3 5 7)
theorem t98862_ok : checkTreeNode 11 72 10 [5,1,9,3,0,8,2,0,7,4] [] [] t98862 = true := by
  decide +kernel
def t98861 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t98861_ok : checkTreeNode 11 72 10 [5,1,0,3,0,8,2,0,7,4] [9] [] t98861 = true := by
  decide +kernel
def t98860 : CertTree := (.branch false t137678 [(2,t137679),(4,t137680),(5,t137681)])
theorem t98860_ok : checkTreeNode 11 72 10 [5,1,0,3,0,0,2,7,8,4] [] [] t98860 = true := by
  dsimp only [t98860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137678_ok,t137679_ok,t137680_ok,t137681_ok]
  decide +kernel
def t98859 : CertTree := (.branch false t137674 [(2,t137675),(4,t137676),(7,t137677)])
theorem t98859_ok : checkTreeNode 11 72 10 [5,1,0,3,0,7,2,0,8,4] [] [] t98859 = true := by
  dsimp only [t98859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137674_ok,t137675_ok,t137676_ok,t137677_ok]
  decide +kernel
def t60800 : CertTree := (.branch false t98865 [(2,t98866),(4,t98867),(5,t98868)])
theorem t60800_ok : checkTreeNode 11 72 9 [5,1,0,3,0,0,2,8,7,4] [] [] t60800 = true := by
  dsimp only [t60800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98865_ok,t98866_ok,t98867_ok,t98868_ok]
  decide +kernel
def t60799 : CertTree := (.branch false t98861 [(2,t98862),(4,t98863),(7,t98864)])
theorem t60799_ok : checkTreeNode 11 72 9 [5,1,0,3,0,8,2,0,7,4] [] [] t60799 = true := by
  dsimp only [t60799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98861_ok,t98862_ok,t98863_ok,t98864_ok]
  decide +kernel
def t60798 : CertTree := (.conflictDup 3 5 8 10)
theorem t60798_ok : checkTreeNode 11 72 9 [5,1,0,3,8,0,2,0,7,4] [] [] t60798 = true := by
  decide +kernel
def t60797 : CertTree := (.conflictDup 2 4 8 10)
theorem t60797_ok : checkTreeNode 11 72 9 [5,1,8,3,0,0,2,0,7,4] [] [] t60797 = true := by
  decide +kernel
def t60796 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t60796_ok : checkTreeNode 11 72 9 [5,1,0,3,0,0,2,0,7,4] [8] [] t60796 = true := by
  decide +kernel
def t60795 : CertTree := (.advance 6 8 t98860)
theorem t60795_ok : checkTreeNode 11 72 9 [5,1,0,3,0,0,2,7,8,4] [] [] t60795 = true := by
  dsimp only [t60795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98860_ok]
  decide +kernel
def t60794 : CertTree := (.dual 20 [(1,p 0x54a4a0524e25262239482c518820c2),(1,p 0x54a4a0524e252622394824418820c2),(1,p 0x2a525029271e294824418820c2)] [])
theorem t60794_ok : checkTreeNode 11 72 9 [5,1,0,3,0,8,2,7,0,4] [] [] t60794 = true := by
  decide +kernel
def t60793 : CertTree := (.dual 10000 [(278,p 0x54a4a0524e54931441882c518828c2),(833,p 0x54a4a0524e44831439882c518828c2),(2500,p 0x4a52)] [])
theorem t60793_ok : checkTreeNode 11 72 9 [5,1,0,3,8,0,2,7,0,4] [] [] t60793 = true := by
  decide +kernel
def t60792 : CertTree := (.conflictDup 1 3 6 8)
theorem t60792_ok : checkTreeNode 11 72 9 [5,1,8,3,0,0,2,7,0,4] [] [] t60792 = true := by
  decide +kernel
def t60791 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t60791_ok : checkTreeNode 11 72 9 [5,1,0,3,0,0,2,7,0,4] [8] [] t60791 = true := by
  decide +kernel
def t60790 : CertTree := (.advance 5 7 t98859)
theorem t60790_ok : checkTreeNode 11 72 9 [5,1,0,3,0,7,2,0,8,4] [] [] t60790 = true := by
  dsimp only [t60790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98859_ok]
  decide +kernel
def t60789 : CertTree := (.dual 20 [(1,p 0x54a4a0524e25262239482c518820c2),(1,p 0x54a4a0524e252622394824418820c2),(1,p 0x2a525029271e294824418820c2)] [])
theorem t60789_ok : checkTreeNode 11 72 9 [5,1,0,3,0,7,2,8,0,4] [] [] t60789 = true := by
  decide +kernel
def t60788 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210),(2142,p 0x4a52)] [])
theorem t60788_ok : checkTreeNode 11 72 9 [5,1,0,3,8,7,2,0,0,4] [] [] t60788 = true := by
  decide +kernel
def t60787 : CertTree := (.conflictDup 1 3 5 7)
theorem t60787_ok : checkTreeNode 11 72 9 [5,1,8,3,0,7,2,0,0,4] [] [] t60787 = true := by
  decide +kernel
def t60786 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t60786_ok : checkTreeNode 11 72 9 [5,1,0,3,0,7,2,0,0,4] [8] [] t60786 = true := by
  decide +kernel
def t31028 : CertTree := (.branch false t60796 [(2,t60797),(4,t60798),(5,t60799),(7,t60800)])
theorem t31028_ok : checkTreeNode 11 72 8 [5,1,0,3,0,0,2,0,7,4] [] [] t31028 = true := by
  dsimp only [t31028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60796_ok,t60797_ok,t60798_ok,t60799_ok,t60800_ok]
  decide +kernel
def t31027 : CertTree := (.branch false t60791 [(2,t60792),(4,t60793),(5,t60794),(8,t60795)])
theorem t31027_ok : checkTreeNode 11 72 8 [5,1,0,3,0,0,2,7,0,4] [] [] t31027 = true := by
  dsimp only [t31027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60791_ok,t60792_ok,t60793_ok,t60794_ok,t60795_ok]
  decide +kernel
def t31026 : CertTree := (.branch false t60786 [(2,t60787),(4,t60788),(7,t60789),(8,t60790)])
theorem t31026_ok : checkTreeNode 11 72 8 [5,1,0,3,0,7,2,0,0,4] [] [] t31026 = true := by
  dsimp only [t31026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60786_ok,t60787_ok,t60788_ok,t60789_ok,t60790_ok]
  decide +kernel
def t31025 : CertTree := (.dual 9 [(1,p 0xaaa520e4c831439882c518828c2)] [])
theorem t31025_ok : checkTreeNode 11 72 8 [5,1,0,3,7,0,2,0,0,4] [] [] t31025 = true := by
  decide +kernel
def t31024 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t31024_ok : checkTreeNode 11 72 8 [5,1,7,3,0,0,2,0,0,4] [] [] t31024 = true := by
  decide +kernel
def t31023 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t31023_ok : checkTreeNode 11 72 8 [5,1,0,3,0,0,2,0,0,4] [7] [] t31023 = true := by
  decide +kernel
def t12941 : CertTree := (.branch false t31023 [(2,t31024),(4,t31025),(5,t31026),(7,t31027),(8,t31028)])
theorem t12941_ok : checkTreeNode 11 72 7 [5,1,0,3,0,0,2,0,0,4] [] [] t12941 = true := by
  dsimp only [t12941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31023_ok,t31024_ok,t31025_ok,t31026_ok,t31027_ok,t31028_ok]
  decide +kernel
def t4128 : CertTree := (.dual 8 [(1,p 0xa9483933c729058a3109)] [])
theorem t4128_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,2,0,5,4] [] [] t4128 = true := by
  decide +kernel
def t4127 : CertTree := (.dual 10001 [(253,p 0x15292814939544829058a3109),(380,p 0x15292814939344829058a3109),(633,p 0x1529281493913462905883109),(253,p 0x54a4a0524e34b14a4083185),(1266,p 0x3)] [])
theorem t4127_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,2,5,0,4] [] [] t4127 = true := by
  decide +kernel
def t4126 : CertTree := (.dual 10001 [(769,p 0x1554a41c520c3c729068c3109),(385,p 0x1554a41c4a0c3c72904883109),(1154,p 0x129485),(1538,p 0x5)] [])
theorem t4126_ok : checkTreeNode 11 72 6 [0,1,0,3,0,5,2,0,0,4] [] [] t4126 = true := by
  decide +kernel
def t4125 : CertTree := (.dual 10000 [(1111,p 0x1554a41c890628831058a310b),(1667,p 0x149485)] [])
theorem t4125_ok : checkTreeNode 11 72 6 [0,1,0,3,5,0,2,0,0,4] [] [] t4125 = true := by
  decide +kernel
def t4124 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a30a510b),(2,p 0xaaa520e44f18a40a5189),(2,p 0x1529081e68a5207),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t4124_ok : checkTreeNode 11 72 6 [0,1,5,3,0,0,2,0,0,4] [] [] t4124 = true := by
  decide +kernel
def t4123 : CertTree := (.advance 0 2 t12941)
theorem t4123_ok : checkTreeNode 11 72 6 [5,1,0,3,0,0,2,0,0,4] [] [] t4123 = true := by
  dsimp only [t4123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12941_ok]
  decide +kernel
def t4122 : CertTree := (.dual 30 [(1,p 0x2aa94839544729068a310b),(2,p 0x2aa9483913c62905883109),(2,p 0xa94840f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t4122_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,2,0,0,4] [5] [] t4122 = true := by
  decide +kernel
def t979 : CertTree := (.branch false t4122 [(0,t4123),(2,t4124),(4,t4125),(5,t4126),(7,t4127),(8,t4128)])
theorem t979_ok : checkTreeNode 11 72 5 [0,1,0,3,0,0,2,0,0,4] [] [] t979 = true := by
  dsimp only [t979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4122_ok,t4123_ok,t4124_ok,t4125_ok,t4126_ok,t4127_ok,t4128_ok]
  decide +kernel
def t978 : CertTree := (.dual 9999 [(667,p 0x54a524a9483933c729058a3109),(666,p 0x54a524a9483913c72905883109),(4667,p 0x14a503)] [])
theorem t978_ok : checkTreeNode 11 72 5 [0,1,0,3,0,0,2,0,4,0] [] [] t978 = true := by
  decide +kernel
def t977 : CertTree := (.dual 10001 [(263,p 0x555292814939544729068a310b),(1053,p 0x55529281493913c62905883109),(789,p 0x54a4a468a5285),(2895,p 0x14a503)] [])
theorem t977_ok : checkTreeNode 11 72 5 [0,1,0,3,0,0,2,4,0,0] [] [] t977 = true := by
  decide +kernel
def t976 : CertTree := (.dual 9999 [(667,p 0x55554a41c4a0c3c729058a3109),(666,p 0x55554a41c420c3c72905883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t976_ok : checkTreeNode 11 72 5 [0,1,0,3,0,4,2,0,0,0] [] [] t976 = true := by
  decide +kernel
def t975 : CertTree := (.dual 9999 [(667,p 0x55554a41c98e628731058a3109),(666,p 0x55554a41c88e62873105883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t975_ok : checkTreeNode 11 72 5 [0,1,0,3,4,0,2,0,0,0] [] [] t975 = true := by
  decide +kernel
def t974 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394818a30a510b),(2,p 0x2aaaa520e44f18a40a5189),(2,p 0x55529081e68a5207),(1,p 0x54a4a468a5285),(9,p 0x14a503)] [])
theorem t974_ok : checkTreeNode 11 72 5 [0,1,4,3,0,0,2,0,0,0] [] [] t974 = true := by
  decide +kernel
def t973 : CertTree := (.dual 9999 [(667,p 0x55554a41c99e39482c518820c2),(666,p 0x55554a41c89e39482c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t973_ok : checkTreeNode 11 72 5 [4,1,0,3,0,0,2,0,0,0] [] [] t973 = true := by
  decide +kernel
def t972 : CertTree := (.dual 30 [(1,p 0xaaaa94839544729068a310b),(2,p 0xaaaa9483913c62905883109),(2,p 0x2aa94840f3452903863107),(1,p 0x54a4a468a5285),(9,p 0x14a503)] [])
theorem t972_ok : checkTreeNode 11 72 5 [0,1,0,3,0,0,2,0,0,0] [4] [] t972 = true := by
  decide +kernel
def t161 : CertTree := (.branch false t972 [(0,t973),(2,t974),(4,t975),(5,t976),(7,t977),(8,t978),(9,t979)])
theorem t161_ok : checkTreeNode 11 72 4 [0,1,0,3,0,0,2,0,0,0] [] [] t161 = true := by
  dsimp only [t161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t972_ok,t973_ok,t974_ok,t975_ok,t976_ok,t977_ok,t978_ok,t979_ok]
  decide +kernel
end Pure11L72
