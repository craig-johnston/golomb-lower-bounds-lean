import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226906 : CertTree := (.conflictDup 0 4 6 10)
theorem t226906_ok : checkTreeNode 11 72 16 [1,8,3,15,13,4,6,14,5,2] [] [] t226906 = true := by
  decide +kernel
def t226905 : CertTree := (.dual 1 [] [])
theorem t226905_ok : checkTreeNode 11 72 16 [1,8,3,0,13,4,6,14,5,2] [15] [] t226905 = true := by
  decide +kernel
def t226904 : CertTree := (.conflictDup 3 5 7 10)
theorem t226904_ok : checkTreeNode 11 72 16 [1,8,3,15,6,4,13,14,5,2] [] [] t226904 = true := by
  decide +kernel
def t226903 : CertTree := (.dual 1 [] [])
theorem t226903_ok : checkTreeNode 11 72 16 [1,8,3,0,6,4,13,14,5,2] [15] [] t226903 = true := by
  decide +kernel
def t226902 : CertTree := (.conflictDup 0 4 7 9)
theorem t226902_ok : checkTreeNode 11 72 16 [1,10,3,6,0,4,8,15,5,2] [] [] t226902 = true := by
  decide +kernel
def t226901 : CertTree := (.conflictDup 1 4 4 6)
theorem t226901_ok : checkTreeNode 11 72 16 [1,10,3,6,15,4,8,0,5,2] [] [] t226901 = true := by
  decide +kernel
def t226900 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t226900_ok : checkTreeNode 11 72 16 [1,10,3,6,0,4,8,0,5,2] [15] [] t226900 = true := by
  decide +kernel
def t226899 : CertTree := (.conflictDup 1 5 6 9)
theorem t226899_ok : checkTreeNode 11 72 16 [1,6,3,14,8,4,15,5,11,2] [] [] t226899 = true := by
  decide +kernel
def t226898 : CertTree := (.dual 4 [(1,p 0x2241cc)] [])
theorem t226898_ok : checkTreeNode 11 72 16 [1,6,3,14,8,4,0,5,11,2] [15] [] t226898 = true := by
  decide +kernel
def t222725 : CertTree := (.conflictDup 4 6 7 9)
theorem t222725_ok : checkTreeNode 11 72 15 [1,8,3,0,14,4,6,13,5,2] [] [] t222725 = true := by
  decide +kernel
def t222724 : CertTree := (.conflictDup 0 4 6 10)
theorem t222724_ok : checkTreeNode 11 72 15 [1,8,3,14,0,4,6,13,5,2] [] [] t222724 = true := by
  decide +kernel
def t222723 : CertTree := (.dual 1 [] [])
theorem t222723_ok : checkTreeNode 11 72 15 [1,8,3,0,0,4,6,13,5,2] [14] [] t222723 = true := by
  decide +kernel
def t222722 : CertTree := (.branch false t226905 [(3,t226906)])
theorem t222722_ok : checkTreeNode 11 72 15 [1,8,3,0,13,4,6,14,5,2] [] [] t222722 = true := by
  dsimp only [t222722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226905_ok,t226906_ok]
  decide +kernel
def t222721 : CertTree := (.conflictDup 2 4 4 6)
theorem t222721_ok : checkTreeNode 11 72 15 [1,8,3,14,13,4,6,0,5,2] [] [] t222721 = true := by
  decide +kernel
def t222720 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t222720_ok : checkTreeNode 11 72 15 [1,8,3,0,13,4,6,0,5,2] [14] [] t222720 = true := by
  decide +kernel
def t222719 : CertTree := (.conflictDup 0 4 6 9)
theorem t222719_ok : checkTreeNode 11 72 15 [1,8,3,13,0,4,6,14,5,2] [] [] t222719 = true := by
  decide +kernel
def t222718 : CertTree := (.conflictDup 1 4 4 7)
theorem t222718_ok : checkTreeNode 11 72 15 [1,8,3,13,14,4,6,0,5,2] [] [] t222718 = true := by
  decide +kernel
def t222717 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t222717_ok : checkTreeNode 11 72 15 [1,8,3,13,0,4,6,0,5,2] [14] [] t222717 = true := by
  decide +kernel
def t222716 : CertTree := (.conflictDup 5 7 7 9)
theorem t222716_ok : checkTreeNode 11 72 15 [1,8,3,0,6,4,14,13,5,2] [] [] t222716 = true := by
  decide +kernel
def t222715 : CertTree := (.conflictDup 3 5 7 10)
theorem t222715_ok : checkTreeNode 11 72 15 [1,8,3,14,6,4,0,13,5,2] [] [] t222715 = true := by
  decide +kernel
def t222714 : CertTree := (.dual 1 [] [])
theorem t222714_ok : checkTreeNode 11 72 15 [1,8,3,0,6,4,0,13,5,2] [14] [] t222714 = true := by
  decide +kernel
def t222713 : CertTree := (.branch false t226903 [(3,t226904)])
theorem t222713_ok : checkTreeNode 11 72 15 [1,8,3,0,6,4,13,14,5,2] [] [] t222713 = true := by
  dsimp only [t222713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226903_ok,t226904_ok]
  decide +kernel
def t222712 : CertTree := (.conflictDup 2 4 5 7)
theorem t222712_ok : checkTreeNode 11 72 15 [1,8,3,14,6,4,13,0,5,2] [] [] t222712 = true := by
  decide +kernel
def t222711 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t222711_ok : checkTreeNode 11 72 15 [1,8,3,0,6,4,13,0,5,2] [14] [] t222711 = true := by
  decide +kernel
def t222710 : CertTree := (.conflictDup 3 5 7 9)
theorem t222710_ok : checkTreeNode 11 72 15 [1,8,3,13,6,4,0,14,5,2] [] [] t222710 = true := by
  decide +kernel
def t222709 : CertTree := (.conflictDup 1 4 4 7)
theorem t222709_ok : checkTreeNode 11 72 15 [1,8,3,13,6,4,14,0,5,2] [] [] t222709 = true := by
  decide +kernel
def t222708 : CertTree := (.dual 1 [] [])
theorem t222708_ok : checkTreeNode 11 72 15 [1,8,3,13,6,4,0,0,5,2] [14] [] t222708 = true := by
  decide +kernel
def t222707 : CertTree := (.branch false t226900 [(4,t226901),(7,t226902)])
theorem t222707_ok : checkTreeNode 11 72 15 [1,10,3,6,0,4,8,0,5,2] [] [] t222707 = true := by
  dsimp only [t222707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226900_ok,t226901_ok,t226902_ok]
  decide +kernel
def t222706 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t222706_ok : checkTreeNode 11 72 15 [1,6,3,0,11,4,8,5,14,2] [] [] t222706 = true := by
  decide +kernel
def t222705 : CertTree := (.conflictDup 2 4 5 8)
theorem t222705_ok : checkTreeNode 11 72 15 [1,6,3,14,11,4,8,5,0,2] [] [] t222705 = true := by
  decide +kernel
def t222704 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t222704_ok : checkTreeNode 11 72 15 [1,6,3,0,11,4,8,5,0,2] [14] [] t222704 = true := by
  decide +kernel
def t222703 : CertTree := (.conflictDup 5 7 7 10)
theorem t222703_ok : checkTreeNode 11 72 15 [1,6,3,0,8,4,14,5,11,2] [] [] t222703 = true := by
  decide +kernel
def t222702 : CertTree := (.branch false t226898 [(6,t226899)])
theorem t222702_ok : checkTreeNode 11 72 15 [1,6,3,14,8,4,0,5,11,2] [] [] t222702 = true := by
  dsimp only [t222702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226898_ok,t226899_ok]
  decide +kernel
def t222701 : CertTree := (.dual 2 [(1,p 0x1ce7122106)] [])
theorem t222701_ok : checkTreeNode 11 72 15 [1,6,3,0,8,4,0,5,11,2] [14] [] t222701 = true := by
  decide +kernel
def t212938 : CertTree := (.branch false t222723 [(3,t222724),(4,t222725)])
theorem t212938_ok : checkTreeNode 11 72 14 [1,8,3,0,0,4,6,13,5,2] [] [] t212938 = true := by
  dsimp only [t212938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222723_ok,t222724_ok,t222725_ok]
  decide +kernel
def t212937 : CertTree := (.branch false t222720 [(3,t222721),(7,t222722)])
theorem t212937_ok : checkTreeNode 11 72 14 [1,8,3,0,13,4,6,0,5,2] [] [] t212937 = true := by
  dsimp only [t212937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222720_ok,t222721_ok,t222722_ok]
  decide +kernel
def t212936 : CertTree := (.branch false t222717 [(4,t222718),(7,t222719)])
theorem t212936_ok : checkTreeNode 11 72 14 [1,8,3,13,0,4,6,0,5,2] [] [] t212936 = true := by
  dsimp only [t212936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222717_ok,t222718_ok,t222719_ok]
  decide +kernel
def t212935 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t212935_ok : checkTreeNode 11 72 14 [1,8,3,0,0,4,6,0,5,2] [13] [] t212935 = true := by
  decide +kernel
def t212934 : CertTree := (.branch false t222714 [(3,t222715),(6,t222716)])
theorem t212934_ok : checkTreeNode 11 72 14 [1,8,3,0,6,4,0,13,5,2] [] [] t212934 = true := by
  dsimp only [t212934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222714_ok,t222715_ok,t222716_ok]
  decide +kernel
def t212933 : CertTree := (.branch false t222711 [(3,t222712),(7,t222713)])
theorem t212933_ok : checkTreeNode 11 72 14 [1,8,3,0,6,4,13,0,5,2] [] [] t212933 = true := by
  dsimp only [t212933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222711_ok,t222712_ok,t222713_ok]
  decide +kernel
def t212932 : CertTree := (.branch false t222708 [(6,t222709),(7,t222710)])
theorem t212932_ok : checkTreeNode 11 72 14 [1,8,3,13,6,4,0,0,5,2] [] [] t212932 = true := by
  dsimp only [t212932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222708_ok,t222709_ok,t222710_ok]
  decide +kernel
def t212931 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t212931_ok : checkTreeNode 11 72 14 [1,8,3,0,6,4,0,0,5,2] [13] [] t212931 = true := by
  decide +kernel
def t212930 : CertTree := (.advance 0 3 t222707)
theorem t212930_ok : checkTreeNode 11 72 14 [1,10,3,6,0,4,8,0,5,2] [] [] t212930 = true := by
  dsimp only [t212930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222707_ok]
  decide +kernel
def t212929 : CertTree := (.branch false t222704 [(3,t222705),(8,t222706)])
theorem t212929_ok : checkTreeNode 11 72 14 [1,6,3,0,11,4,8,5,0,2] [] [] t212929 = true := by
  dsimp only [t212929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222704_ok,t222705_ok,t222706_ok]
  decide +kernel
def t212928 : CertTree := (.branch false t222701 [(3,t222702),(6,t222703)])
theorem t212928_ok : checkTreeNode 11 72 14 [1,6,3,0,8,4,0,5,11,2] [] [] t212928 = true := by
  dsimp only [t212928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222701_ok,t222702_ok,t222703_ok]
  decide +kernel
def t212927 : CertTree := (.conflictDup 5 7 8 10)
theorem t212927_ok : checkTreeNode 11 72 14 [1,6,3,0,8,4,11,5,13,2] [] [] t212927 = true := by
  decide +kernel
def t212926 : CertTree := (.conflictDup 2 4 6 8)
theorem t212926_ok : checkTreeNode 11 72 14 [1,6,3,13,8,4,11,5,0,2] [] [] t212926 = true := by
  decide +kernel
def t212925 : CertTree := (.dual 2 [(1,p 0x2929122106)] [])
theorem t212925_ok : checkTreeNode 11 72 14 [1,6,3,0,8,4,11,5,0,2] [13] [] t212925 = true := by
  decide +kernel
def t212924 : CertTree := (.conflictDup 1 4 7 10)
theorem t212924_ok : checkTreeNode 11 72 14 [1,6,3,11,8,4,0,5,13,2] [] [] t212924 = true := by
  decide +kernel
def t212923 : CertTree := (.conflictDup 2 5 5 8)
theorem t212923_ok : checkTreeNode 11 72 14 [1,6,3,11,8,4,13,5,0,2] [] [] t212923 = true := by
  decide +kernel
def t212922 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t212922_ok : checkTreeNode 11 72 14 [1,6,3,11,8,4,0,5,0,2] [13] [] t212922 = true := by
  decide +kernel
def t212921 : CertTree := (.conflictDup 1 4 7 10)
theorem t212921_ok : checkTreeNode 11 72 14 [1,11,3,7,0,4,5,13,6,2] [] [] t212921 = true := by
  decide +kernel
def t212920 : CertTree := (.conflictDup 0 4 4 7)
theorem t212920_ok : checkTreeNode 11 72 14 [1,11,3,7,13,4,5,0,6,2] [] [] t212920 = true := by
  decide +kernel
def t212919 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t212919_ok : checkTreeNode 11 72 14 [1,11,3,7,0,4,5,0,6,2] [13] [] t212919 = true := by
  decide +kernel
def t193766 : CertTree := (.conflictDup 4 6 7 10)
theorem t193766_ok : checkTreeNode 11 72 13 [1,0,3,8,12,4,6,9,5,2] [] [] t193766 = true := by
  decide +kernel
def t193765 : CertTree := (.conflictDup 0 3 7 10)
theorem t193765_ok : checkTreeNode 11 72 13 [1,12,3,8,0,4,6,9,5,2] [] [] t193765 = true := by
  decide +kernel
def t193764 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t193764_ok : checkTreeNode 11 72 13 [1,0,3,8,0,4,6,9,5,2] [12] [] t193764 = true := by
  decide +kernel
def t193763 : CertTree := (.conflictDup 4 7 7 10)
theorem t193763_ok : checkTreeNode 11 72 13 [1,0,3,8,9,4,6,12,5,2] [] [] t193763 = true := by
  decide +kernel
def t193762 : CertTree := (.conflictDup 0 2 4 6)
theorem t193762_ok : checkTreeNode 11 72 13 [1,12,3,8,9,4,6,0,5,2] [] [] t193762 = true := by
  decide +kernel
def t193761 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t193761_ok : checkTreeNode 11 72 13 [1,0,3,8,9,4,6,0,5,2] [12] [] t193761 = true := by
  decide +kernel
def t193760 : CertTree := (.branch false t212935 [(3,t212936),(4,t212937),(7,t212938)])
theorem t193760_ok : checkTreeNode 11 72 13 [1,8,3,0,0,4,6,0,5,2] [] [] t193760 = true := by
  dsimp only [t193760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212935_ok,t212936_ok,t212937_ok,t212938_ok]
  decide +kernel
def t193759 : CertTree := (.conflictDup 4 7 7 10)
theorem t193759_ok : checkTreeNode 11 72 13 [1,0,3,8,6,4,9,12,5,2] [] [] t193759 = true := by
  decide +kernel
def t193758 : CertTree := (.conflictDup 0 2 5 7)
theorem t193758_ok : checkTreeNode 11 72 13 [1,12,3,8,6,4,9,0,5,2] [] [] t193758 = true := by
  decide +kernel
def t193757 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t193757_ok : checkTreeNode 11 72 13 [1,0,3,8,6,4,9,0,5,2] [12] [] t193757 = true := by
  decide +kernel
def t193756 : CertTree := (.branch false t212931 [(3,t212932),(6,t212933),(7,t212934)])
theorem t193756_ok : checkTreeNode 11 72 13 [1,8,3,0,6,4,0,0,5,2] [] [] t193756 = true := by
  dsimp only [t193756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212931_ok,t212932_ok,t212933_ok,t212934_ok]
  decide +kernel
def t193755 : CertTree := (.advance 1 3 t212930)
theorem t193755_ok : checkTreeNode 11 72 13 [1,10,3,6,0,4,8,0,5,2] [] [] t193755 = true := by
  dsimp only [t193755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212930_ok]
  decide +kernel
def t193754 : CertTree := (.advance 6 8 t212929)
theorem t193754_ok : checkTreeNode 11 72 13 [1,6,3,0,11,4,8,5,0,2] [] [] t193754 = true := by
  dsimp only [t193754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212929_ok]
  decide +kernel
def t193753 : CertTree := (.advance 8 10 t212928)
theorem t193753_ok : checkTreeNode 11 72 13 [1,6,3,0,8,4,0,5,11,2] [] [] t193753 = true := by
  dsimp only [t193753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212928_ok]
  decide +kernel
def t193752 : CertTree := (.branch false t212925 [(3,t212926),(8,t212927)])
theorem t193752_ok : checkTreeNode 11 72 13 [1,6,3,0,8,4,11,5,0,2] [] [] t193752 = true := by
  dsimp only [t193752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212925_ok,t212926_ok,t212927_ok]
  decide +kernel
def t193751 : CertTree := (.branch false t212922 [(6,t212923),(8,t212924)])
theorem t193751_ok : checkTreeNode 11 72 13 [1,6,3,11,8,4,0,5,0,2] [] [] t193751 = true := by
  dsimp only [t193751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212922_ok,t212923_ok,t212924_ok]
  decide +kernel
def t193750 : CertTree := (.conflictDup 2 5 7 10)
theorem t193750_ok : checkTreeNode 11 72 13 [1,0,3,10,7,4,5,12,6,2] [] [] t193750 = true := by
  decide +kernel
def t193749 : CertTree := (.conflictDup 0 3 4 7)
theorem t193749_ok : checkTreeNode 11 72 13 [1,12,3,10,7,4,5,0,6,2] [] [] t193749 = true := by
  decide +kernel
def t193748 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t193748_ok : checkTreeNode 11 72 13 [1,0,3,10,7,4,5,0,6,2] [12] [] t193748 = true := by
  decide +kernel
def t193747 : CertTree := (.conflictDup 3 5 7 10)
theorem t193747_ok : checkTreeNode 11 72 13 [1,0,3,7,12,4,5,11,6,2] [] [] t193747 = true := by
  decide +kernel
def t193746 : CertTree := (.conflictDup 1 4 6 9)
theorem t193746_ok : checkTreeNode 11 72 13 [1,12,3,7,0,4,5,11,6,2] [] [] t193746 = true := by
  decide +kernel
def t193745 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t193745_ok : checkTreeNode 11 72 13 [1,0,3,7,0,4,5,11,6,2] [12] [] t193745 = true := by
  decide +kernel
def t193744 : CertTree := (.conflictDup 4 7 7 10)
theorem t193744_ok : checkTreeNode 11 72 13 [1,0,3,7,11,4,5,12,6,2] [] [] t193744 = true := by
  decide +kernel
def t193743 : CertTree := (.conflictDup 1 3 4 6)
theorem t193743_ok : checkTreeNode 11 72 13 [1,12,3,7,11,4,5,0,6,2] [] [] t193743 = true := by
  decide +kernel
def t193742 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t193742_ok : checkTreeNode 11 72 13 [1,0,3,7,11,4,5,0,6,2] [12] [] t193742 = true := by
  decide +kernel
def t193741 : CertTree := (.branch false t212919 [(4,t212920),(7,t212921)])
theorem t193741_ok : checkTreeNode 11 72 13 [1,11,3,7,0,4,5,0,6,2] [] [] t193741 = true := by
  dsimp only [t193741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212919_ok,t212920_ok,t212921_ok]
  decide +kernel
def t164760 : CertTree := (.branch false t193764 [(1,t193765),(4,t193766)])
theorem t164760_ok : checkTreeNode 11 72 12 [1,0,3,8,0,4,6,9,5,2] [] [] t164760 = true := by
  dsimp only [t164760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193764_ok,t193765_ok,t193766_ok]
  decide +kernel
def t164759 : CertTree := (.branch false t193761 [(1,t193762),(7,t193763)])
theorem t164759_ok : checkTreeNode 11 72 12 [1,0,3,8,9,4,6,0,5,2] [] [] t164759 = true := by
  dsimp only [t164759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193761_ok,t193762_ok,t193763_ok]
  decide +kernel
def t164758 : CertTree := (.advance 0 3 t193760)
theorem t164758_ok : checkTreeNode 11 72 12 [1,8,3,0,0,4,6,0,5,2] [] [] t164758 = true := by
  dsimp only [t164758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193760_ok]
  decide +kernel
def t164757 : CertTree := (.conflictDup 2 4 7 9)
theorem t164757_ok : checkTreeNode 11 72 12 [1,0,3,11,6,4,8,9,5,2] [] [] t164757 = true := by
  decide +kernel
def t164756 : CertTree := (.conflictDup 1 3 7 9)
theorem t164756_ok : checkTreeNode 11 72 12 [1,11,3,0,6,4,8,9,5,2] [] [] t164756 = true := by
  decide +kernel
def t164755 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t164755_ok : checkTreeNode 11 72 12 [1,0,3,0,6,4,8,9,5,2] [11] [] t164755 = true := by
  decide +kernel
def t164754 : CertTree := (.branch false t193757 [(1,t193758),(7,t193759)])
theorem t164754_ok : checkTreeNode 11 72 12 [1,0,3,8,6,4,9,0,5,2] [] [] t164754 = true := by
  dsimp only [t164754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193757_ok,t193758_ok,t193759_ok]
  decide +kernel
def t164753 : CertTree := (.advance 0 3 t193756)
theorem t164753_ok : checkTreeNode 11 72 12 [1,8,3,0,6,4,0,0,5,2] [] [] t164753 = true := by
  dsimp only [t164753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193756_ok]
  decide +kernel
def t164752 : CertTree := (.conflictDup 4 6 7 10)
theorem t164752_ok : checkTreeNode 11 72 12 [1,0,3,6,11,4,10,8,5,2] [] [] t164752 = true := by
  decide +kernel
def t164751 : CertTree := (.conflictDup 0 3 7 10)
theorem t164751_ok : checkTreeNode 11 72 12 [1,11,3,6,0,4,10,8,5,2] [] [] t164751 = true := by
  decide +kernel
def t164750 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t164750_ok : checkTreeNode 11 72 12 [1,0,3,6,0,4,10,8,5,2] [11] [] t164750 = true := by
  decide +kernel
def t164749 : CertTree := (.conflictDup 5 7 7 10)
theorem t164749_ok : checkTreeNode 11 72 12 [1,0,3,6,10,4,11,8,5,2] [] [] t164749 = true := by
  decide +kernel
def t164748 : CertTree := (.conflictDup 0 3 7 10)
theorem t164748_ok : checkTreeNode 11 72 12 [1,11,3,6,10,4,0,8,5,2] [] [] t164748 = true := by
  decide +kernel
def t164747 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t164747_ok : checkTreeNode 11 72 12 [1,0,3,6,10,4,0,8,5,2] [11] [] t164747 = true := by
  decide +kernel
def t164746 : CertTree := (.conflictDup 3 5 7 10)
theorem t164746_ok : checkTreeNode 11 72 12 [1,0,3,6,11,4,8,10,5,2] [] [] t164746 = true := by
  decide +kernel
def t164745 : CertTree := (.conflictDup 0 3 7 9)
theorem t164745_ok : checkTreeNode 11 72 12 [1,11,3,6,0,4,8,10,5,2] [] [] t164745 = true := by
  decide +kernel
def t164744 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t164744_ok : checkTreeNode 11 72 12 [1,0,3,6,0,4,8,10,5,2] [11] [] t164744 = true := by
  decide +kernel
def t164743 : CertTree := (.conflictDup 3 5 7 9)
theorem t164743_ok : checkTreeNode 11 72 12 [1,0,3,6,10,4,8,11,5,2] [] [] t164743 = true := by
  decide +kernel
def t164742 : CertTree := (.conflictDup 0 2 5 7)
theorem t164742_ok : checkTreeNode 11 72 12 [1,11,3,6,10,4,8,0,5,2] [] [] t164742 = true := by
  decide +kernel
def t164741 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t164741_ok : checkTreeNode 11 72 12 [1,0,3,6,10,4,8,0,5,2] [11] [] t164741 = true := by
  decide +kernel
def t164740 : CertTree := (.advance 5 7 t193755)
theorem t164740_ok : checkTreeNode 11 72 12 [1,10,3,6,0,4,8,0,5,2] [] [] t164740 = true := by
  dsimp only [t164740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193755_ok]
  decide +kernel
def t164739 : CertTree := (.conflictDup 6 8 8 10)
theorem t164739_ok : checkTreeNode 11 72 12 [1,6,3,0,0,4,8,5,11,2] [] [] t164739 = true := by
  decide +kernel
def t164738 : CertTree := (.advance 5 7 t193754)
theorem t164738_ok : checkTreeNode 11 72 12 [1,6,3,0,11,4,8,5,0,2] [] [] t164738 = true := by
  dsimp only [t164738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193754_ok]
  decide +kernel
def t164737 : CertTree := (.dual 10000 [(3333,p 0x5494a0314a),(3334,p 0x294a)] [])
theorem t164737_ok : checkTreeNode 11 72 12 [1,6,3,11,0,4,8,5,0,2] [] [] t164737 = true := by
  decide +kernel
def t164736 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t164736_ok : checkTreeNode 11 72 12 [1,6,3,0,0,4,8,5,0,2] [11] [] t164736 = true := by
  decide +kernel
def t164735 : CertTree := (.advance 4 6 t193753)
theorem t164735_ok : checkTreeNode 11 72 12 [1,6,3,0,8,4,0,5,11,2] [] [] t164735 = true := by
  dsimp only [t164735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193753_ok]
  decide +kernel
def t164734 : CertTree := (.advance 4 6 t193752)
theorem t164734_ok : checkTreeNode 11 72 12 [1,6,3,0,8,4,11,5,0,2] [] [] t164734 = true := by
  dsimp only [t164734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193752_ok]
  decide +kernel
def t164733 : CertTree := (.advance 4 6 t193751)
theorem t164733_ok : checkTreeNode 11 72 12 [1,6,3,11,8,4,0,5,0,2] [] [] t164733 = true := by
  dsimp only [t164733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193751_ok]
  decide +kernel
def t164732 : CertTree := (.dual 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0xa9294111ce6122106),(833,p 0x14948739c2108)] [])
theorem t164732_ok : checkTreeNode 11 72 12 [1,6,3,0,8,4,0,5,0,2] [11] [] t164732 = true := by
  decide +kernel
def t164731 : CertTree := (.branch false t193748 [(1,t193749),(7,t193750)])
theorem t164731_ok : checkTreeNode 11 72 12 [1,0,3,10,7,4,5,0,6,2] [] [] t164731 = true := by
  dsimp only [t164731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193748_ok,t193749_ok,t193750_ok]
  decide +kernel
def t164730 : CertTree := (.branch false t193745 [(1,t193746),(4,t193747)])
theorem t164730_ok : checkTreeNode 11 72 12 [1,0,3,7,0,4,5,11,6,2] [] [] t164730 = true := by
  dsimp only [t164730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193745_ok,t193746_ok,t193747_ok]
  decide +kernel
def t164729 : CertTree := (.branch false t193742 [(1,t193743),(7,t193744)])
theorem t164729_ok : checkTreeNode 11 72 12 [1,0,3,7,11,4,5,0,6,2] [] [] t164729 = true := by
  dsimp only [t164729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193742_ok,t193743_ok,t193744_ok]
  decide +kernel
def t164728 : CertTree := (.advance 0 2 t193741)
theorem t164728_ok : checkTreeNode 11 72 12 [1,11,3,7,0,4,5,0,6,2] [] [] t164728 = true := by
  dsimp only [t164728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193741_ok]
  decide +kernel
def t164727 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t164727_ok : checkTreeNode 11 72 12 [1,0,3,7,0,4,5,0,6,2] [11] [] t164727 = true := by
  decide +kernel
def t128160 : CertTree := (.advance 2 4 t164760)
theorem t128160_ok : checkTreeNode 11 72 11 [1,0,3,8,0,4,6,9,5,2] [] [] t128160 = true := by
  dsimp only [t128160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164760_ok]
  decide +kernel
def t128159 : CertTree := (.advance 2 4 t164759)
theorem t128159_ok : checkTreeNode 11 72 11 [1,0,3,8,9,4,6,0,5,2] [] [] t128159 = true := by
  dsimp only [t128159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164759_ok]
  decide +kernel
def t128158 : CertTree := (.advance 1 3 t164758)
theorem t128158_ok : checkTreeNode 11 72 11 [1,8,3,0,0,4,6,0,5,2] [] [] t128158 = true := by
  dsimp only [t128158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164758_ok]
  decide +kernel
def t128157 : CertTree := (.branch false t164755 [(1,t164756),(3,t164757)])
theorem t128157_ok : checkTreeNode 11 72 11 [1,0,3,0,6,4,8,9,5,2] [] [] t128157 = true := by
  dsimp only [t128157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164755_ok,t164756_ok,t164757_ok]
  decide +kernel
def t128156 : CertTree := (.advance 2 4 t164754)
theorem t128156_ok : checkTreeNode 11 72 11 [1,0,3,8,6,4,9,0,5,2] [] [] t128156 = true := by
  dsimp only [t128156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164754_ok]
  decide +kernel
def t128155 : CertTree := (.advance 1 3 t164753)
theorem t128155_ok : checkTreeNode 11 72 11 [1,8,3,0,6,4,0,0,5,2] [] [] t128155 = true := by
  dsimp only [t128155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164753_ok]
  decide +kernel
def t128154 : CertTree := (.branch false t164750 [(1,t164751),(4,t164752)])
theorem t128154_ok : checkTreeNode 11 72 11 [1,0,3,6,0,4,10,8,5,2] [] [] t128154 = true := by
  dsimp only [t128154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164750_ok,t164751_ok,t164752_ok]
  decide +kernel
def t128153 : CertTree := (.branch false t164747 [(1,t164748),(6,t164749)])
theorem t128153_ok : checkTreeNode 11 72 11 [1,0,3,6,10,4,0,8,5,2] [] [] t128153 = true := by
  dsimp only [t128153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164747_ok,t164748_ok,t164749_ok]
  decide +kernel
def t128152 : CertTree := (.conflictDup 1 3 7 9)
theorem t128152_ok : checkTreeNode 11 72 11 [1,10,3,6,0,4,0,8,5,2] [] [] t128152 = true := by
  decide +kernel
def t128151 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t128151_ok : checkTreeNode 11 72 11 [1,0,3,6,0,4,0,8,5,2] [10] [] t128151 = true := by
  decide +kernel
def t128150 : CertTree := (.branch false t164744 [(1,t164745),(4,t164746)])
theorem t128150_ok : checkTreeNode 11 72 11 [1,0,3,6,0,4,8,10,5,2] [] [] t128150 = true := by
  dsimp only [t128150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164744_ok,t164745_ok,t164746_ok]
  decide +kernel
def t128149 : CertTree := (.branch false t164741 [(1,t164742),(7,t164743)])
theorem t128149_ok : checkTreeNode 11 72 11 [1,0,3,6,10,4,8,0,5,2] [] [] t128149 = true := by
  dsimp only [t128149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164741_ok,t164742_ok,t164743_ok]
  decide +kernel
def t128148 : CertTree := (.advance 0 2 t164740)
theorem t128148_ok : checkTreeNode 11 72 11 [1,10,3,6,0,4,8,0,5,2] [] [] t128148 = true := by
  dsimp only [t128148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164740_ok]
  decide +kernel
def t128147 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t128147_ok : checkTreeNode 11 72 11 [1,0,3,6,0,4,8,0,5,2] [10] [] t128147 = true := by
  decide +kernel
def t128146 : CertTree := (.conflictDup 2 5 7 10)
theorem t128146_ok : checkTreeNode 11 72 11 [1,0,3,6,8,4,0,10,5,2] [] [] t128146 = true := by
  decide +kernel
def t128145 : CertTree := (.conflictDup 3 5 5 7)
theorem t128145_ok : checkTreeNode 11 72 11 [1,0,3,6,8,4,10,0,5,2] [] [] t128145 = true := by
  decide +kernel
def t128144 : CertTree := (.conflictDup 0 3 3 5)
theorem t128144_ok : checkTreeNode 11 72 11 [1,10,3,6,8,4,0,0,5,2] [] [] t128144 = true := by
  decide +kernel
def t128143 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t128143_ok : checkTreeNode 11 72 11 [1,0,3,6,8,4,0,0,5,2] [10] [] t128143 = true := by
  decide +kernel
def t128142 : CertTree := (.branch false t164736 [(3,t164737),(4,t164738),(8,t164739)])
theorem t128142_ok : checkTreeNode 11 72 11 [1,6,3,0,0,4,8,5,0,2] [] [] t128142 = true := by
  dsimp only [t128142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164736_ok,t164737_ok,t164738_ok,t164739_ok]
  decide +kernel
def t128141 : CertTree := (.branch false t164732 [(3,t164733),(6,t164734),(8,t164735)])
theorem t128141_ok : checkTreeNode 11 72 11 [1,6,3,0,8,4,0,5,0,2] [] [] t128141 = true := by
  dsimp only [t128141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164732_ok,t164733_ok,t164734_ok,t164735_ok]
  decide +kernel
def t128140 : CertTree := (.conflictDup 4 7 7 9)
theorem t128140_ok : checkTreeNode 11 72 11 [1,0,3,0,7,4,5,10,6,2] [] [] t128140 = true := by
  decide +kernel
def t128139 : CertTree := (.advance 4 6 t164731)
theorem t128139_ok : checkTreeNode 11 72 11 [1,0,3,10,7,4,5,0,6,2] [] [] t128139 = true := by
  dsimp only [t128139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164731_ok]
  decide +kernel
def t128138 : CertTree := (.conflictDup 0 2 4 6)
theorem t128138_ok : checkTreeNode 11 72 11 [1,10,3,0,7,4,5,0,6,2] [] [] t128138 = true := by
  decide +kernel
def t128137 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t128137_ok : checkTreeNode 11 72 11 [1,0,3,0,7,4,5,0,6,2] [10] [] t128137 = true := by
  decide +kernel
def t128136 : CertTree := (.branch false t164727 [(1,t164728),(4,t164729),(7,t164730)])
theorem t128136_ok : checkTreeNode 11 72 11 [1,0,3,7,0,4,5,0,6,2] [] [] t128136 = true := by
  dsimp only [t128136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164727_ok,t164728_ok,t164729_ok,t164730_ok]
  decide +kernel
def t88689 : CertTree := (.conflictDup 5 7 7 10)
theorem t88689_ok : checkTreeNode 11 72 10 [1,0,3,0,8,4,9,6,5,2] [] [] t88689 = true := by
  decide +kernel
def t88688 : CertTree := (.conflictDup 2 4 4 6)
theorem t88688_ok : checkTreeNode 11 72 10 [1,0,3,9,8,4,0,6,5,2] [] [] t88688 = true := by
  decide +kernel
def t88687 : CertTree := (.conflictDup 0 3 7 10)
theorem t88687_ok : checkTreeNode 11 72 10 [1,9,3,0,8,4,0,6,5,2] [] [] t88687 = true := by
  decide +kernel
def t88686 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(1429,p 0x78e730b10830e1882)] [])
theorem t88686_ok : checkTreeNode 11 72 10 [1,0,3,0,8,4,0,6,5,2] [9] [] t88686 = true := by
  decide +kernel
def t88685 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(1429,p 0xb10830e1882)] [])
theorem t88685_ok : checkTreeNode 11 72 10 [1,0,3,0,8,4,6,9,5,2] [] [] t88685 = true := by
  decide +kernel
def t88684 : CertTree := (.conflictDup 2 4 4 6)
theorem t88684_ok : checkTreeNode 11 72 10 [1,0,3,9,8,4,6,0,5,2] [] [] t88684 = true := by
  decide +kernel
def t88683 : CertTree := (.conflictDup 0 2 5 7)
theorem t88683_ok : checkTreeNode 11 72 10 [1,9,3,0,8,4,6,0,5,2] [] [] t88683 = true := by
  decide +kernel
def t88682 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(1667,p 0xa1082)] [])
theorem t88682_ok : checkTreeNode 11 72 10 [1,0,3,0,8,4,6,0,5,2] [9] [] t88682 = true := by
  decide +kernel
def t88681 : CertTree := (.advance 5 7 t128160)
theorem t88681_ok : checkTreeNode 11 72 10 [1,0,3,8,0,4,6,9,5,2] [] [] t88681 = true := by
  dsimp only [t88681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128160_ok]
  decide +kernel
def t88680 : CertTree := (.advance 5 7 t128159)
theorem t88680_ok : checkTreeNode 11 72 10 [1,0,3,8,9,4,6,0,5,2] [] [] t88680 = true := by
  dsimp only [t88680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128159_ok]
  decide +kernel
def t88679 : CertTree := (.conflictDup 0 2 5 7)
theorem t88679_ok : checkTreeNode 11 72 10 [1,9,3,8,0,4,6,0,5,2] [] [] t88679 = true := by
  decide +kernel
def t88678 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t88678_ok : checkTreeNode 11 72 10 [1,0,3,8,0,4,6,0,5,2] [9] [] t88678 = true := by
  decide +kernel
def t88677 : CertTree := (.advance 5 7 t128158)
theorem t88677_ok : checkTreeNode 11 72 10 [1,8,3,0,0,4,6,0,5,2] [] [] t88677 = true := by
  dsimp only [t88677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128158_ok]
  decide +kernel
def t88676 : CertTree := (.conflictDup 5 7 7 9)
theorem t88676_ok : checkTreeNode 11 72 10 [1,0,3,0,6,4,9,8,5,2] [] [] t88676 = true := by
  decide +kernel
def t88675 : CertTree := (.conflictDup 3 5 7 10)
theorem t88675_ok : checkTreeNode 11 72 10 [1,0,3,9,6,4,0,8,5,2] [] [] t88675 = true := by
  decide +kernel
def t88674 : CertTree := (.conflictDup 0 3 7 9)
theorem t88674_ok : checkTreeNode 11 72 10 [1,9,3,0,6,4,0,8,5,2] [] [] t88674 = true := by
  decide +kernel
def t88673 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(1429,p 0x78e730b10830e1882)] [])
theorem t88673_ok : checkTreeNode 11 72 10 [1,0,3,0,6,4,0,8,5,2] [9] [] t88673 = true := by
  decide +kernel
def t88672 : CertTree := (.advance 4 6 t128157)
theorem t88672_ok : checkTreeNode 11 72 10 [1,0,3,0,6,4,8,9,5,2] [] [] t88672 = true := by
  dsimp only [t88672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128157_ok]
  decide +kernel
def t88671 : CertTree := (.conflictDup 2 4 5 7)
theorem t88671_ok : checkTreeNode 11 72 10 [1,0,3,9,6,4,8,0,5,2] [] [] t88671 = true := by
  decide +kernel
def t88670 : CertTree := (.conflictDup 1 3 5 7)
theorem t88670_ok : checkTreeNode 11 72 10 [1,9,3,0,6,4,8,0,5,2] [] [] t88670 = true := by
  decide +kernel
def t88669 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(1667,p 0xa1082)] [])
theorem t88669_ok : checkTreeNode 11 72 10 [1,0,3,0,6,4,8,0,5,2] [9] [] t88669 = true := by
  decide +kernel
def t88668 : CertTree := (.conflictDup 3 5 7 9)
theorem t88668_ok : checkTreeNode 11 72 10 [1,0,3,8,6,4,0,9,5,2] [] [] t88668 = true := by
  decide +kernel
def t88667 : CertTree := (.advance 4 6 t128156)
theorem t88667_ok : checkTreeNode 11 72 10 [1,0,3,8,6,4,9,0,5,2] [] [] t88667 = true := by
  dsimp only [t88667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128156_ok]
  decide +kernel
def t88666 : CertTree := (.conflictDup 0 2 4 6)
theorem t88666_ok : checkTreeNode 11 72 10 [1,9,3,8,6,4,0,0,5,2] [] [] t88666 = true := by
  decide +kernel
def t88665 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t88665_ok : checkTreeNode 11 72 10 [1,0,3,8,6,4,0,0,5,2] [9] [] t88665 = true := by
  decide +kernel
def t88664 : CertTree := (.advance 4 6 t128155)
theorem t88664_ok : checkTreeNode 11 72 10 [1,8,3,0,6,4,0,0,5,2] [] [] t88664 = true := by
  dsimp only [t88664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128155_ok]
  decide +kernel
def t88663 : CertTree := (.branch false t128151 [(1,t128152),(4,t128153),(6,t128154)])
theorem t88663_ok : checkTreeNode 11 72 10 [1,0,3,6,0,4,0,8,5,2] [] [] t88663 = true := by
  dsimp only [t88663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128151_ok,t128152_ok,t128153_ok,t128154_ok]
  decide +kernel
def t88662 : CertTree := (.branch false t128147 [(1,t128148),(4,t128149),(7,t128150)])
theorem t88662_ok : checkTreeNode 11 72 10 [1,0,3,6,0,4,8,0,5,2] [] [] t88662 = true := by
  dsimp only [t88662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128147_ok,t128148_ok,t128149_ok,t128150_ok]
  decide +kernel
def t88661 : CertTree := (.branch false t128143 [(1,t128144),(6,t128145),(7,t128146)])
theorem t88661_ok : checkTreeNode 11 72 10 [1,0,3,6,8,4,0,0,5,2] [] [] t88661 = true := by
  dsimp only [t88661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128143_ok,t128144_ok,t128145_ok,t128146_ok]
  decide +kernel
def t88660 : CertTree := (.conflictDup 5 7 7 10)
theorem t88660_ok : checkTreeNode 11 72 10 [1,0,3,7,0,4,9,5,6,2] [] [] t88660 = true := by
  decide +kernel
def t88659 : CertTree := (.conflictDup 4 6 7 10)
theorem t88659_ok : checkTreeNode 11 72 10 [1,0,3,7,9,4,0,5,6,2] [] [] t88659 = true := by
  decide +kernel
def t88658 : CertTree := (.conflictDup 0 3 7 10)
theorem t88658_ok : checkTreeNode 11 72 10 [1,9,3,7,0,4,0,5,6,2] [] [] t88658 = true := by
  decide +kernel
def t88657 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t88657_ok : checkTreeNode 11 72 10 [1,0,3,7,0,4,0,5,6,2] [9] [] t88657 = true := by
  decide +kernel
def t88656 : CertTree := (.advance 0 3 t128142)
theorem t88656_ok : checkTreeNode 11 72 10 [1,6,3,0,0,4,8,5,0,2] [] [] t88656 = true := by
  dsimp only [t88656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128142_ok]
  decide +kernel
def t88655 : CertTree := (.advance 0 3 t128141)
theorem t88655_ok : checkTreeNode 11 72 10 [1,6,3,0,8,4,0,5,0,2] [] [] t88655 = true := by
  dsimp only [t88655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128141_ok]
  decide +kernel
def t88654 : CertTree := (.branch false t128137 [(1,t128138),(3,t128139),(7,t128140)])
theorem t88654_ok : checkTreeNode 11 72 10 [1,0,3,0,7,4,5,0,6,2] [] [] t88654 = true := by
  dsimp only [t88654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128137_ok,t128138_ok,t128139_ok,t128140_ok]
  decide +kernel
def t88653 : CertTree := (.advance 2 4 t128136)
theorem t88653_ok : checkTreeNode 11 72 10 [1,0,3,7,0,4,5,0,6,2] [] [] t88653 = true := by
  dsimp only [t88653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128136_ok]
  decide +kernel
def t53216 : CertTree := (.dual 10000 [(806,p 0x44d1883122082),(968,p 0x34b10830e1882),(323,p 0x34910830e1882)] [])
theorem t53216_ok : checkTreeNode 11 72 9 [1,0,3,0,0,4,8,6,5,2] [] [] t53216 = true := by
  decide +kernel
def t53215 : CertTree := (.branch false t88686 [(1,t88687),(3,t88688),(6,t88689)])
theorem t53215_ok : checkTreeNode 11 72 9 [1,0,3,0,8,4,0,6,5,2] [] [] t53215 = true := by
  dsimp only [t53215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88686_ok,t88687_ok,t88688_ok,t88689_ok]
  decide +kernel
def t53214 : CertTree := (.conflictDup 2 4 7 9)
theorem t53214_ok : checkTreeNode 11 72 9 [1,0,3,8,0,4,0,6,5,2] [] [] t53214 = true := by
  decide +kernel
def t53213 : CertTree := (.conflictDup 1 3 7 9)
theorem t53213_ok : checkTreeNode 11 72 9 [1,8,3,0,0,4,0,6,5,2] [] [] t53213 = true := by
  decide +kernel
def t53212 : CertTree := (.dual 10000 [(806,p 0x2a51cc44d1883122082),(323,p 0x2239cc34b10830e1882),(645,p 0x39ce34b10830e1882),(323,p 0x39ce34910830e1882)] [])
theorem t53212_ok : checkTreeNode 11 72 9 [1,0,3,0,0,4,0,6,5,2] [8] [] t53212 = true := by
  decide +kernel
def t53211 : CertTree := (.dual 10 [(1,p 0x3cd1483122082),(1,p 0x3cb10830e1882)] [])
theorem t53211_ok : checkTreeNode 11 72 9 [1,0,3,0,0,4,6,8,5,2] [] [] t53211 = true := by
  decide +kernel
def t53210 : CertTree := (.branch false t88682 [(1,t88683),(3,t88684),(7,t88685)])
theorem t53210_ok : checkTreeNode 11 72 9 [1,0,3,0,8,4,6,0,5,2] [] [] t53210 = true := by
  dsimp only [t53210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88682_ok,t88683_ok,t88684_ok,t88685_ok]
  decide +kernel
def t53209 : CertTree := (.branch false t88678 [(1,t88679),(4,t88680),(7,t88681)])
theorem t53209_ok : checkTreeNode 11 72 9 [1,0,3,8,0,4,6,0,5,2] [] [] t53209 = true := by
  dsimp only [t53209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88678_ok,t88679_ok,t88680_ok,t88681_ok]
  decide +kernel
def t53208 : CertTree := (.advance 0 2 t88677)
theorem t53208_ok : checkTreeNode 11 72 9 [1,8,3,0,0,4,6,0,5,2] [] [] t53208 = true := by
  dsimp only [t53208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88677_ok]
  decide +kernel
def t53207 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd1883122082),(1,p 0x4a1034910830e1882)] [])
theorem t53207_ok : checkTreeNode 11 72 9 [1,0,3,0,0,4,6,0,5,2] [8] [] t53207 = true := by
  decide +kernel
def t53206 : CertTree := (.branch false t88673 [(1,t88674),(3,t88675),(6,t88676)])
theorem t53206_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,0,8,5,2] [] [] t53206 = true := by
  dsimp only [t53206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88673_ok,t88674_ok,t88675_ok,t88676_ok]
  decide +kernel
def t53205 : CertTree := (.branch false t88669 [(1,t88670),(3,t88671),(7,t88672)])
theorem t53205_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,8,0,5,2] [] [] t53205 = true := by
  dsimp only [t53205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88669_ok,t88670_ok,t88671_ok,t88672_ok]
  decide +kernel
def t53204 : CertTree := (.branch false t88665 [(1,t88666),(6,t88667),(7,t88668)])
theorem t53204_ok : checkTreeNode 11 72 9 [1,0,3,8,6,4,0,0,5,2] [] [] t53204 = true := by
  dsimp only [t53204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88665_ok,t88666_ok,t88667_ok,t88668_ok]
  decide +kernel
def t53203 : CertTree := (.advance 0 2 t88664)
theorem t53203_ok : checkTreeNode 11 72 9 [1,8,3,0,6,4,0,0,5,2] [] [] t53203 = true := by
  dsimp only [t53203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88664_ok]
  decide +kernel
def t53202 : CertTree := (.dual 10000 [(714,p 0x55524e60e728d1883122082),(1429,p 0x54f1ce60e728b10830e1882)] [])
theorem t53202_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,0,0,5,2] [8] [] t53202 = true := by
  decide +kernel
def t53201 : CertTree := (.advance 2 4 t88663)
theorem t53201_ok : checkTreeNode 11 72 9 [1,0,3,6,0,4,0,8,5,2] [] [] t53201 = true := by
  dsimp only [t53201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88663_ok]
  decide +kernel
def t53200 : CertTree := (.advance 2 4 t88662)
theorem t53200_ok : checkTreeNode 11 72 9 [1,0,3,6,0,4,8,0,5,2] [] [] t53200 = true := by
  dsimp only [t53200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88662_ok]
  decide +kernel
def t53199 : CertTree := (.advance 2 4 t88661)
theorem t53199_ok : checkTreeNode 11 72 9 [1,0,3,6,8,4,0,0,5,2] [] [] t53199 = true := by
  dsimp only [t53199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88661_ok]
  decide +kernel
def t53198 : CertTree := (.conflictDup 0 2 2 4)
theorem t53198_ok : checkTreeNode 11 72 9 [1,8,3,6,0,4,0,0,5,2] [] [] t53198 = true := by
  decide +kernel
def t53197 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t53197_ok : checkTreeNode 11 72 9 [1,0,3,6,0,4,0,0,5,2] [8] [] t53197 = true := by
  decide +kernel
def t53196 : CertTree := (.branch false t88657 [(1,t88658),(4,t88659),(6,t88660)])
theorem t53196_ok : checkTreeNode 11 72 9 [1,0,3,7,0,4,0,5,6,2] [] [] t53196 = true := by
  dsimp only [t53196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88657_ok,t88658_ok,t88659_ok,t88660_ok]
  decide +kernel
def t53195 : CertTree := (.conflictDup 5 7 7 9)
theorem t53195_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,8,5,7,2] [] [] t53195 = true := by
  decide +kernel
def t53194 : CertTree := (.conflictDup 3 5 7 10)
theorem t53194_ok : checkTreeNode 11 72 9 [1,0,3,8,6,4,0,5,7,2] [] [] t53194 = true := by
  decide +kernel
def t53193 : CertTree := (.conflictDup 0 2 8 10)
theorem t53193_ok : checkTreeNode 11 72 9 [1,8,3,0,6,4,0,5,7,2] [] [] t53193 = true := by
  decide +kernel
def t53192 : CertTree := (.dual 10000 [(714,p 0x1524e60e728d1883122082),(1429,p 0xf1ce60e728b10830e1882)] [])
theorem t53192_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,0,5,7,2] [8] [] t53192 = true := by
  decide +kernel
def t53191 : CertTree := (.conflictDup 4 6 8 10)
theorem t53191_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,7,5,8,2] [] [] t53191 = true := by
  decide +kernel
def t53190 : CertTree := (.conflictDup 2 4 5 7)
theorem t53190_ok : checkTreeNode 11 72 9 [1,0,3,8,6,4,7,5,0,2] [] [] t53190 = true := by
  decide +kernel
def t53189 : CertTree := (.conflictDup 0 3 6 8)
theorem t53189_ok : checkTreeNode 11 72 9 [1,8,3,0,6,4,7,5,0,2] [] [] t53189 = true := by
  decide +kernel
def t53188 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53188_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,7,5,0,2] [8] [] t53188 = true := by
  decide +kernel
def t53187 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t53187_ok : checkTreeNode 11 72 9 [1,0,3,6,0,4,7,5,8,2] [] [] t53187 = true := by
  decide +kernel
def t53186 : CertTree := (.conflictDup 4 6 6 8)
theorem t53186_ok : checkTreeNode 11 72 9 [1,0,3,6,8,4,7,5,0,2] [] [] t53186 = true := by
  decide +kernel
def t53185 : CertTree := (.conflictDup 0 3 6 8)
theorem t53185_ok : checkTreeNode 11 72 9 [1,8,3,6,0,4,7,5,0,2] [] [] t53185 = true := by
  decide +kernel
def t53184 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t53184_ok : checkTreeNode 11 72 9 [1,0,3,6,0,4,7,5,0,2] [8] [] t53184 = true := by
  decide +kernel
def t53183 : CertTree := (.conflictDup 3 5 7 9)
theorem t53183_ok : checkTreeNode 11 72 9 [1,0,3,6,7,4,0,5,8,2] [] [] t53183 = true := by
  decide +kernel
def t53182 : CertTree := (.conflictDup 3 5 6 8)
theorem t53182_ok : checkTreeNode 11 72 9 [1,0,3,6,7,4,8,5,0,2] [] [] t53182 = true := by
  decide +kernel
def t53181 : CertTree := (.conflictDup 1 3 4 6)
theorem t53181_ok : checkTreeNode 11 72 9 [1,8,3,6,7,4,0,5,0,2] [] [] t53181 = true := by
  decide +kernel
def t53180 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t53180_ok : checkTreeNode 11 72 9 [1,0,3,6,7,4,0,5,0,2] [8] [] t53180 = true := by
  decide +kernel
def t53179 : CertTree := (.conflictDup 0 3 8 10)
theorem t53179_ok : checkTreeNode 11 72 9 [1,6,3,0,0,4,0,5,8,2] [] [] t53179 = true := by
  decide +kernel
def t53178 : CertTree := (.advance 1 3 t88656)
theorem t53178_ok : checkTreeNode 11 72 9 [1,6,3,0,0,4,8,5,0,2] [] [] t53178 = true := by
  dsimp only [t53178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88656_ok]
  decide +kernel
def t53177 : CertTree := (.advance 1 3 t88655)
theorem t53177_ok : checkTreeNode 11 72 9 [1,6,3,0,8,4,0,5,0,2] [] [] t53177 = true := by
  dsimp only [t53177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88655_ok]
  decide +kernel
def t53176 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t53176_ok : checkTreeNode 11 72 9 [1,6,3,8,0,4,0,5,0,2] [] [] t53176 = true := by
  decide +kernel
def t53175 : CertTree := (.dual 8 [(1,p 0xa94941520e61e68a41842082102),(1,p 0x52521ce71a2108)] [])
theorem t53175_ok : checkTreeNode 11 72 9 [1,6,3,0,0,4,0,5,0,2] [8] [] t53175 = true := by
  decide +kernel
def t53174 : CertTree := (.advance 5 7 t88654)
theorem t53174_ok : checkTreeNode 11 72 9 [1,0,3,0,7,4,5,0,6,2] [] [] t53174 = true := by
  dsimp only [t53174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88654_ok]
  decide +kernel
def t53173 : CertTree := (.advance 5 7 t88653)
theorem t53173_ok : checkTreeNode 11 72 9 [1,0,3,7,0,4,5,0,6,2] [] [] t53173 = true := by
  dsimp only [t53173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88653_ok]
  decide +kernel
def t53172 : CertTree := (.conflictDup 2 4 8 10)
theorem t53172_ok : checkTreeNode 11 72 9 [1,0,3,7,0,4,5,6,8,2] [] [] t53172 = true := by
  decide +kernel
def t53171 : CertTree := (.conflictDup 3 5 5 8)
theorem t53171_ok : checkTreeNode 11 72 9 [1,0,3,7,8,4,5,6,0,2] [] [] t53171 = true := by
  decide +kernel
def t53170 : CertTree := (.conflictDup 1 3 6 8)
theorem t53170_ok : checkTreeNode 11 72 9 [1,8,3,7,0,4,5,6,0,2] [] [] t53170 = true := by
  decide +kernel
def t53169 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t53169_ok : checkTreeNode 11 72 9 [1,0,3,7,0,4,5,6,0,2] [8] [] t53169 = true := by
  decide +kernel
def t53168 : CertTree := (.conflictDup 4 6 8 10)
theorem t53168_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,5,7,8,2] [] [] t53168 = true := by
  decide +kernel
def t53167 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t53167_ok : checkTreeNode 11 72 9 [1,0,3,8,6,4,5,7,0,2] [] [] t53167 = true := by
  decide +kernel
def t53166 : CertTree := (.conflictDup 0 3 6 8)
theorem t53166_ok : checkTreeNode 11 72 9 [1,8,3,0,6,4,5,7,0,2] [] [] t53166 = true := by
  decide +kernel
def t53165 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t53165_ok : checkTreeNode 11 72 9 [1,0,3,0,6,4,5,7,0,2] [8] [] t53165 = true := by
  decide +kernel
def t27225 : CertTree := (.branch false t53212 [(1,t53213),(3,t53214),(4,t53215),(6,t53216)])
theorem t27225_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,0,6,5,2] [] [] t27225 = true := by
  dsimp only [t27225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53212_ok,t53213_ok,t53214_ok,t53215_ok,t53216_ok]
  decide +kernel
def t27224 : CertTree := (.branch false t53207 [(1,t53208),(3,t53209),(4,t53210),(7,t53211)])
theorem t27224_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,6,0,5,2] [] [] t27224 = true := by
  dsimp only [t27224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53207_ok,t53208_ok,t53209_ok,t53210_ok,t53211_ok]
  decide +kernel
def t27223 : CertTree := (.branch false t53202 [(1,t53203),(3,t53204),(6,t53205),(7,t53206)])
theorem t27223_ok : checkTreeNode 11 72 8 [1,0,3,0,6,4,0,0,5,2] [] [] t27223 = true := by
  dsimp only [t27223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53202_ok,t53203_ok,t53204_ok,t53205_ok,t53206_ok]
  decide +kernel
def t27222 : CertTree := (.branch false t53197 [(1,t53198),(4,t53199),(6,t53200),(7,t53201)])
theorem t27222_ok : checkTreeNode 11 72 8 [1,0,3,6,0,4,0,0,5,2] [] [] t27222 = true := by
  dsimp only [t27222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53197_ok,t53198_ok,t53199_ok,t53200_ok,t53201_ok]
  decide +kernel
def t27221 : CertTree := (.conflictDup 5 7 7 9)
theorem t27221_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,7,5,6,2] [] [] t27221 = true := by
  decide +kernel
def t27220 : CertTree := (.conflictDup 4 6 7 9)
theorem t27220_ok : checkTreeNode 11 72 8 [1,0,3,0,7,4,0,5,6,2] [] [] t27220 = true := by
  decide +kernel
def t27219 : CertTree := (.advance 8 10 t53196)
theorem t27219_ok : checkTreeNode 11 72 8 [1,0,3,7,0,4,0,5,6,2] [] [] t27219 = true := by
  dsimp only [t27219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53196_ok]
  decide +kernel
def t27218 : CertTree := (.conflictDup 0 2 8 10)
theorem t27218_ok : checkTreeNode 11 72 8 [1,7,3,0,0,4,0,5,6,2] [] [] t27218 = true := by
  decide +kernel
def t27217 : CertTree := (.dual 10 [(1,p 0x2a49cc3cd1883122082),(1,p 0x1e39cc34910830e1882)] [])
theorem t27217_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,0,5,6,2] [7] [] t27217 = true := by
  decide +kernel
def t27216 : CertTree := (.dual 8 [(2,p 0x34b14830e1882)] [])
theorem t27216_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,6,5,7,2] [] [] t27216 = true := by
  decide +kernel
def t27215 : CertTree := (.conflictDup 4 6 6 8)
theorem t27215_ok : checkTreeNode 11 72 8 [1,0,3,0,7,4,6,5,0,2] [] [] t27215 = true := by
  decide +kernel
def t27214 : CertTree := (.conflictDup 2 4 5 7)
theorem t27214_ok : checkTreeNode 11 72 8 [1,0,3,7,0,4,6,5,0,2] [] [] t27214 = true := by
  decide +kernel
def t27213 : CertTree := (.conflictDup 0 3 6 8)
theorem t27213_ok : checkTreeNode 11 72 8 [1,7,3,0,0,4,6,5,0,2] [] [] t27213 = true := by
  decide +kernel
def t27212 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t27212_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,6,5,0,2] [7] [] t27212 = true := by
  decide +kernel
def t27211 : CertTree := (.branch false t53192 [(1,t53193),(3,t53194),(6,t53195)])
theorem t27211_ok : checkTreeNode 11 72 8 [1,0,3,0,6,4,0,5,7,2] [] [] t27211 = true := by
  dsimp only [t27211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53192_ok,t53193_ok,t53194_ok,t53195_ok]
  decide +kernel
def t27210 : CertTree := (.branch false t53188 [(1,t53189),(3,t53190),(8,t53191)])
theorem t27210_ok : checkTreeNode 11 72 8 [1,0,3,0,6,4,7,5,0,2] [] [] t27210 = true := by
  dsimp only [t27210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53188_ok,t53189_ok,t53190_ok,t53191_ok]
  decide +kernel
def t27209 : CertTree := (.conflictDup 2 4 4 6)
theorem t27209_ok : checkTreeNode 11 72 8 [1,0,3,7,6,4,0,5,0,2] [] [] t27209 = true := by
  decide +kernel
def t27208 : CertTree := (.conflictDup 1 3 4 6)
theorem t27208_ok : checkTreeNode 11 72 8 [1,7,3,0,6,4,0,5,0,2] [] [] t27208 = true := by
  decide +kernel
def t27207 : CertTree := (.dual 5000 [(357,p 0xa94941528e610728f1883162882),(536,p 0x1529281e39cc14840e1882)] [])
theorem t27207_ok : checkTreeNode 11 72 8 [1,0,3,0,6,4,0,5,0,2] [7] [] t27207 = true := by
  decide +kernel
def t27206 : CertTree := (.conflictDup 2 4 8 10)
theorem t27206_ok : checkTreeNode 11 72 8 [1,0,3,6,0,4,0,5,7,2] [] [] t27206 = true := by
  decide +kernel
def t27205 : CertTree := (.branch false t53184 [(1,t53185),(4,t53186),(8,t53187)])
theorem t27205_ok : checkTreeNode 11 72 8 [1,0,3,6,0,4,7,5,0,2] [] [] t27205 = true := by
  dsimp only [t27205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53184_ok,t53185_ok,t53186_ok,t53187_ok]
  decide +kernel
def t27204 : CertTree := (.branch false t53180 [(1,t53181),(6,t53182),(8,t53183)])
theorem t27204_ok : checkTreeNode 11 72 8 [1,0,3,6,7,4,0,5,0,2] [] [] t27204 = true := by
  dsimp only [t27204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53180_ok,t53181_ok,t53182_ok,t53183_ok]
  decide +kernel
def t27203 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t27203_ok : checkTreeNode 11 72 8 [1,7,3,6,0,4,0,5,0,2] [] [] t27203 = true := by
  decide +kernel
def t27202 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t27202_ok : checkTreeNode 11 72 8 [1,0,3,6,0,4,0,5,0,2] [7] [] t27202 = true := by
  decide +kernel
def t27201 : CertTree := (.branch false t53175 [(3,t53176),(4,t53177),(6,t53178),(8,t53179)])
theorem t27201_ok : checkTreeNode 11 72 8 [1,6,3,0,0,4,0,5,0,2] [] [] t27201 = true := by
  dsimp only [t27201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53175_ok,t53176_ok,t53177_ok,t53178_ok,t53179_ok]
  decide +kernel
def t27200 : CertTree := (.dual 8 [(2,p 0x34b14830e1882)] [])
theorem t27200_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,5,7,6,2] [] [] t27200 = true := by
  decide +kernel
def t27199 : CertTree := (.advance 8 10 t53174)
theorem t27199_ok : checkTreeNode 11 72 8 [1,0,3,0,7,4,5,0,6,2] [] [] t27199 = true := by
  dsimp only [t27199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53174_ok]
  decide +kernel
def t27198 : CertTree := (.advance 8 10 t53173)
theorem t27198_ok : checkTreeNode 11 72 8 [1,0,3,7,0,4,5,0,6,2] [] [] t27198 = true := by
  dsimp only [t27198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53173_ok]
  decide +kernel
def t27197 : CertTree := (.conflictDup 0 2 8 10)
theorem t27197_ok : checkTreeNode 11 72 8 [1,7,3,0,0,4,5,0,6,2] [] [] t27197 = true := by
  decide +kernel
def t27196 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd1883122082),(1,p 0x4a1034910830e1882)] [])
theorem t27196_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,5,0,6,2] [7] [] t27196 = true := by
  decide +kernel
def t27195 : CertTree := (.conflictDup 5 7 8 10)
theorem t27195_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,5,6,7,2] [] [] t27195 = true := by
  decide +kernel
def t27194 : CertTree := (.conflictDup 4 6 6 8)
theorem t27194_ok : checkTreeNode 11 72 8 [1,0,3,0,7,4,5,6,0,2] [] [] t27194 = true := by
  decide +kernel
def t27193 : CertTree := (.branch false t53169 [(1,t53170),(4,t53171),(8,t53172)])
theorem t27193_ok : checkTreeNode 11 72 8 [1,0,3,7,0,4,5,6,0,2] [] [] t27193 = true := by
  dsimp only [t27193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53169_ok,t53170_ok,t53171_ok,t53172_ok]
  decide +kernel
def t27192 : CertTree := (.conflictDup 0 3 6 8)
theorem t27192_ok : checkTreeNode 11 72 8 [1,7,3,0,0,4,5,6,0,2] [] [] t27192 = true := by
  decide +kernel
def t27191 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t27191_ok : checkTreeNode 11 72 8 [1,0,3,0,0,4,5,6,0,2] [7] [] t27191 = true := by
  decide +kernel
def t27190 : CertTree := (.conflictDup 5 7 8 10)
theorem t27190_ok : checkTreeNode 11 72 8 [1,0,3,0,6,4,5,0,7,2] [] [] t27190 = true := by
  decide +kernel
def t27189 : CertTree := (.branch false t53165 [(1,t53166),(3,t53167),(8,t53168)])
theorem t27189_ok : checkTreeNode 11 72 8 [1,0,3,0,6,4,5,7,0,2] [] [] t27189 = true := by
  dsimp only [t27189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53165_ok,t53166_ok,t53167_ok,t53168_ok]
  decide +kernel
def t27188 : CertTree := (.conflictDup 2 4 4 6)
theorem t27188_ok : checkTreeNode 11 72 8 [1,0,3,7,6,4,5,0,0,2] [] [] t27188 = true := by
  decide +kernel
def t27187 : CertTree := (.conflictDup 1 3 4 6)
theorem t27187_ok : checkTreeNode 11 72 8 [1,7,3,0,6,4,5,0,0,2] [] [] t27187 = true := by
  decide +kernel
def t27186 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t27186_ok : checkTreeNode 11 72 8 [1,0,3,0,6,4,5,0,0,2] [7] [] t27186 = true := by
  decide +kernel
def t11200 : CertTree := (.advance 8 10 t27225)
theorem t11200_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,0,6,5,2] [] [] t11200 = true := by
  dsimp only [t11200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27225_ok]
  decide +kernel
def t11199 : CertTree := (.advance 8 10 t27224)
theorem t11199_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,6,0,5,2] [] [] t11199 = true := by
  dsimp only [t11199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27224_ok]
  decide +kernel
def t11198 : CertTree := (.advance 8 10 t27223)
theorem t11198_ok : checkTreeNode 11 72 7 [1,0,3,0,6,4,0,0,5,2] [] [] t11198 = true := by
  dsimp only [t11198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27223_ok]
  decide +kernel
def t11197 : CertTree := (.advance 8 10 t27222)
theorem t11197_ok : checkTreeNode 11 72 7 [1,0,3,6,0,4,0,0,5,2] [] [] t11197 = true := by
  dsimp only [t11197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27222_ok]
  decide +kernel
def t11196 : CertTree := (.conflictDup 0 2 8 10)
theorem t11196_ok : checkTreeNode 11 72 7 [1,6,3,0,0,4,0,0,5,2] [] [] t11196 = true := by
  decide +kernel
def t11195 : CertTree := (.dual 10000 [(490,p 0xaaa51cc44d1883122082),(392,p 0xaaa41cc3cd1883122082),(589,p 0xa9e39cc34b10830e1882),(588,p 0x89e39cc34910830e1882),(392,p 0x294a)] [])
theorem t11195_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,0,0,5,2] [6] [] t11195 = true := by
  decide +kernel
def t11194 : CertTree := (.branch false t27217 [(1,t27218),(3,t27219),(4,t27220),(6,t27221)])
theorem t11194_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,0,5,6,2] [] [] t11194 = true := by
  dsimp only [t11194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27217_ok,t27218_ok,t27219_ok,t27220_ok,t27221_ok]
  decide +kernel
def t11193 : CertTree := (.branch false t27212 [(1,t27213),(3,t27214),(4,t27215),(8,t27216)])
theorem t11193_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,6,5,0,2] [] [] t11193 = true := by
  dsimp only [t11193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27212_ok,t27213_ok,t27214_ok,t27215_ok,t27216_ok]
  decide +kernel
def t11192 : CertTree := (.branch false t27207 [(1,t27208),(3,t27209),(6,t27210),(8,t27211)])
theorem t11192_ok : checkTreeNode 11 72 7 [1,0,3,0,6,4,0,5,0,2] [] [] t11192 = true := by
  dsimp only [t11192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27207_ok,t27208_ok,t27209_ok,t27210_ok,t27211_ok]
  decide +kernel
def t11191 : CertTree := (.branch false t27202 [(1,t27203),(4,t27204),(6,t27205),(8,t27206)])
theorem t11191_ok : checkTreeNode 11 72 7 [1,0,3,6,0,4,0,5,0,2] [] [] t11191 = true := by
  dsimp only [t11191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27202_ok,t27203_ok,t27204_ok,t27205_ok,t27206_ok]
  decide +kernel
def t11190 : CertTree := (.advance 0 2 t27201)
theorem t11190_ok : checkTreeNode 11 72 7 [1,6,3,0,0,4,0,5,0,2] [] [] t11190 = true := by
  dsimp only [t11190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27201_ok]
  decide +kernel
def t11189 : CertTree := (.dual 16 [(2,p 0x1529282a41cc3cd1483122082),(1,p 0x54a4a078e730d14840e1882)] [])
theorem t11189_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,0,5,0,2] [6] [] t11189 = true := by
  decide +kernel
def t11188 : CertTree := (.branch false t27196 [(1,t27197),(3,t27198),(4,t27199),(7,t27200)])
theorem t11188_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,5,0,6,2] [] [] t11188 = true := by
  dsimp only [t11188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27196_ok,t27197_ok,t27198_ok,t27199_ok,t27200_ok]
  decide +kernel
def t11187 : CertTree := (.branch false t27191 [(1,t27192),(3,t27193),(4,t27194),(8,t27195)])
theorem t11187_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,5,6,0,2] [] [] t11187 = true := by
  dsimp only [t11187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27191_ok,t27192_ok,t27193_ok,t27194_ok,t27195_ok]
  decide +kernel
def t11186 : CertTree := (.branch false t27186 [(1,t27187),(3,t27188),(7,t27189),(8,t27190)])
theorem t11186_ok : checkTreeNode 11 72 7 [1,0,3,0,6,4,5,0,0,2] [] [] t11186 = true := by
  dsimp only [t11186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27186_ok,t27187_ok,t27188_ok,t27189_ok,t27190_ok]
  decide +kernel
def t11185 : CertTree := (.conflictDup 2 4 5 7)
theorem t11185_ok : checkTreeNode 11 72 7 [1,0,3,6,0,4,5,0,0,2] [] [] t11185 = true := by
  decide +kernel
def t11184 : CertTree := (.conflictDup 1 3 5 7)
theorem t11184_ok : checkTreeNode 11 72 7 [1,6,3,0,0,4,5,0,0,2] [] [] t11184 = true := by
  decide +kernel
def t11183 : CertTree := (.dual 10005 [(556,p 0x1554a41c520c44f1c831a2082),(1111,p 0x154c841c420c3c91083121882)] [])
theorem t11183_ok : checkTreeNode 11 72 7 [1,0,3,0,0,4,5,0,0,2] [6] [] t11183 = true := by
  decide +kernel
def t3560 : CertTree := (.dual 10002 [(1364,p 0x2aa9483913cd1483122082),(454,p 0x2a42103cd10840a1082),(455,p 0x14948d14a50a1082)] [])
theorem t3560_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,4,0,0,2] [5] [] t3560 = true := by
  decide +kernel
def t3559 : CertTree := (.branch false t11195 [(1,t11196),(3,t11197),(4,t11198),(6,t11199),(7,t11200)])
theorem t3559_ok : checkTreeNode 11 72 6 [1,0,3,0,0,4,0,0,5,2] [] [] t3559 = true := by
  dsimp only [t3559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11195_ok,t11196_ok,t11197_ok,t11198_ok,t11199_ok,t11200_ok]
  decide +kernel
def t3558 : CertTree := (.branch false t11189 [(1,t11190),(3,t11191),(4,t11192),(6,t11193),(8,t11194)])
theorem t3558_ok : checkTreeNode 11 72 6 [1,0,3,0,0,4,0,5,0,2] [] [] t3558 = true := by
  dsimp only [t3558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11189_ok,t11190_ok,t11191_ok,t11192_ok,t11193_ok,t11194_ok]
  decide +kernel
def t3557 : CertTree := (.branch false t11183 [(1,t11184),(3,t11185),(4,t11186),(7,t11187),(8,t11188)])
theorem t3557_ok : checkTreeNode 11 72 6 [1,0,3,0,0,4,5,0,0,2] [] [] t3557 = true := by
  dsimp only [t3557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11183_ok,t11184_ok,t11185_ok,t11186_ok,t11187_ok,t11188_ok]
  decide +kernel
end Pure11L72
