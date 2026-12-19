import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208190 : CertTree := (.conflictDup 0 3 8 11)
theorem t208190_ok : checkTreeNode 12 85 16 [1,2,15,7,5,11,9,13,8,6,4] [] [] t208190 = true := by
  decide +kernel
def t208189 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208189_ok : checkTreeNode 12 85 16 [1,2,0,7,5,11,9,13,8,6,4] [15] [] t208189 = true := by
  decide +kernel
def t201772 : CertTree := (.conflictDup 4 7 7 9)
theorem t201772_ok : checkTreeNode 12 85 15 [1,2,0,8,5,7,11,14,9,6,4] [] [] t201772 = true := by
  decide +kernel
def t201771 : CertTree := (.dual 3 [(1,p 0x26420e)] [])
theorem t201771_ok : checkTreeNode 12 85 15 [1,2,14,8,5,7,11,0,9,6,4] [] [] t201771 = true := by
  decide +kernel
def t201770 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201770_ok : checkTreeNode 12 85 15 [1,2,0,8,5,7,11,0,9,6,4] [14] [] t201770 = true := by
  decide +kernel
def t201769 : CertTree := (.branch false t208189 [(2,t208190)])
theorem t201769_ok : checkTreeNode 12 85 15 [1,2,0,7,5,11,9,13,8,6,4] [] [] t201769 = true := by
  dsimp only [t201769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208189_ok,t208190_ok]
  decide +kernel
def t201759 : CertTree := (.conflictDup 2 4 8 11)
theorem t201759_ok : checkTreeNode 12 85 15 [1,2,14,5,8,12,11,7,9,6,4] [] [] t201759 = true := by
  decide +kernel
def t201758 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t201758_ok : checkTreeNode 12 85 15 [1,2,0,5,8,12,11,7,9,6,4] [14] [] t201758 = true := by
  decide +kernel
def t187014 : CertTree := (.conflictDup 3 5 8 11)
theorem t187014_ok : checkTreeNode 12 85 14 [1,2,0,13,5,7,9,11,8,6,4] [] [] t187014 = true := by
  decide +kernel
def t187013 : CertTree := (.conflictDup 0 3 5 7)
theorem t187013_ok : checkTreeNode 12 85 14 [1,2,13,0,5,7,9,11,8,6,4] [] [] t187013 = true := by
  decide +kernel
def t187012 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t187012_ok : checkTreeNode 12 85 14 [1,2,0,0,5,7,9,11,8,6,4] [13] [] t187012 = true := by
  decide +kernel
def t187011 : CertTree := (.conflictDup 4 7 8 11)
theorem t187011_ok : checkTreeNode 12 85 14 [1,2,0,9,5,7,11,8,13,6,4] [] [] t187011 = true := by
  decide +kernel
def t187010 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t187010_ok : checkTreeNode 12 85 14 [1,2,13,9,5,7,11,8,0,6,4] [] [] t187010 = true := by
  decide +kernel
def t187009 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187009_ok : checkTreeNode 12 85 14 [1,2,0,9,5,7,11,8,0,6,4] [13] [] t187009 = true := by
  decide +kernel
def t187008 : CertTree := (.conflictDup 3 6 8 11)
theorem t187008_ok : checkTreeNode 12 85 14 [1,2,0,11,5,7,8,9,13,6,4] [] [] t187008 = true := by
  decide +kernel
def t187007 : CertTree := (.conflictDup 2 4 5 8)
theorem t187007_ok : checkTreeNode 12 85 14 [1,2,13,11,5,7,8,9,0,6,4] [] [] t187007 = true := by
  decide +kernel
def t187006 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187006_ok : checkTreeNode 12 85 14 [1,2,0,11,5,7,8,9,0,6,4] [13] [] t187006 = true := by
  decide +kernel
def t187005 : CertTree := (.conflictDup 6 8 8 10)
theorem t187005_ok : checkTreeNode 12 85 14 [1,2,0,9,5,7,8,11,13,6,4] [] [] t187005 = true := by
  decide +kernel
def t187004 : CertTree := (.conflictDup 1 3 5 7)
theorem t187004_ok : checkTreeNode 12 85 14 [1,2,13,9,5,7,8,11,0,6,4] [] [] t187004 = true := by
  decide +kernel
def t187003 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187003_ok : checkTreeNode 12 85 14 [1,2,0,9,5,7,8,11,0,6,4] [13] [] t187003 = true := by
  decide +kernel
def t187002 : CertTree := (.branch false t201770 [(2,t201771),(7,t201772)])
theorem t187002_ok : checkTreeNode 12 85 14 [1,2,0,8,5,7,11,0,9,6,4] [] [] t187002 = true := by
  dsimp only [t187002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201770_ok,t201771_ok,t201772_ok]
  decide +kernel
def t187001 : CertTree := (.conflictDup 4 6 8 11)
theorem t187001_ok : checkTreeNode 12 85 14 [1,2,0,7,5,13,11,9,8,6,4] [] [] t187001 = true := by
  decide +kernel
def t187000 : CertTree := (.conflictDup 1 5 7 11)
theorem t187000_ok : checkTreeNode 12 85 14 [1,2,13,7,5,0,11,9,8,6,4] [] [] t187000 = true := by
  decide +kernel
def t186999 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186999_ok : checkTreeNode 12 85 14 [1,2,0,7,5,0,11,9,8,6,4] [13] [] t186999 = true := by
  decide +kernel
def t186998 : CertTree := (.conflictDup 4 6 8 11)
theorem t186998_ok : checkTreeNode 12 85 14 [1,2,0,7,5,13,9,11,8,6,4] [] [] t186998 = true := by
  decide +kernel
def t186997 : CertTree := (.conflictDup 2 5 7 10)
theorem t186997_ok : checkTreeNode 12 85 14 [1,2,13,7,5,0,9,11,8,6,4] [] [] t186997 = true := by
  decide +kernel
def t186996 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186996_ok : checkTreeNode 12 85 14 [1,2,0,7,5,0,9,11,8,6,4] [13] [] t186996 = true := by
  decide +kernel
def t186995 : CertTree := (.advance 8 10 t201769)
theorem t186995_ok : checkTreeNode 12 85 14 [1,2,0,7,5,11,9,13,8,6,4] [] [] t186995 = true := by
  dsimp only [t186995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201769_ok]
  decide +kernel
def t186994 : CertTree := (.conflictDup 2 4 5 7)
theorem t186994_ok : checkTreeNode 12 85 14 [1,2,13,7,5,11,9,0,8,6,4] [] [] t186994 = true := by
  decide +kernel
def t186993 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186993_ok : checkTreeNode 12 85 14 [1,2,0,7,5,11,9,0,8,6,4] [13] [] t186993 = true := by
  decide +kernel
def t186992 : CertTree := (.conflictDup 3 6 8 11)
theorem t186992_ok : checkTreeNode 12 85 14 [1,2,0,7,5,11,9,8,13,6,4] [] [] t186992 = true := by
  decide +kernel
def t186991 : CertTree := (.conflictDup 0 5 5 8)
theorem t186991_ok : checkTreeNode 12 85 14 [1,2,13,7,5,11,9,8,0,6,4] [] [] t186991 = true := by
  decide +kernel
def t186990 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186990_ok : checkTreeNode 12 85 14 [1,2,0,7,5,11,9,8,0,6,4] [13] [] t186990 = true := by
  decide +kernel
def t186989 : CertTree := (.conflictDup 6 8 8 10)
theorem t186989_ok : checkTreeNode 12 85 14 [1,2,0,7,5,9,11,8,13,6,4] [] [] t186989 = true := by
  decide +kernel
def t186988 : CertTree := (.conflictDup 0 5 5 8)
theorem t186988_ok : checkTreeNode 12 85 14 [1,2,13,7,5,9,11,8,0,6,4] [] [] t186988 = true := by
  decide +kernel
def t186987 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186987_ok : checkTreeNode 12 85 14 [1,2,0,7,5,9,11,8,0,6,4] [13] [] t186987 = true := by
  decide +kernel
def t186986 : CertTree := (.conflictDup 3 6 8 11)
theorem t186986_ok : checkTreeNode 12 85 14 [1,2,0,7,5,11,8,9,13,6,4] [] [] t186986 = true := by
  decide +kernel
def t186985 : CertTree := (.conflictDup 0 5 5 8)
theorem t186985_ok : checkTreeNode 12 85 14 [1,2,13,7,5,11,8,9,0,6,4] [] [] t186985 = true := by
  decide +kernel
def t186984 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186984_ok : checkTreeNode 12 85 14 [1,2,0,7,5,11,8,9,0,6,4] [13] [] t186984 = true := by
  decide +kernel
def t186983 : CertTree := (.conflictDup 6 8 8 10)
theorem t186983_ok : checkTreeNode 12 85 14 [1,2,0,7,5,9,8,11,13,6,4] [] [] t186983 = true := by
  decide +kernel
def t186982 : CertTree := (.conflictDup 0 5 5 8)
theorem t186982_ok : checkTreeNode 12 85 14 [1,2,13,7,5,9,8,11,0,6,4] [] [] t186982 = true := by
  decide +kernel
def t186981 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186981_ok : checkTreeNode 12 85 14 [1,2,0,7,5,9,8,11,0,6,4] [13] [] t186981 = true := by
  decide +kernel
def t186949 : CertTree := (.branch false t201758 [(2,t201759)])
theorem t186949_ok : checkTreeNode 12 85 14 [1,2,0,5,8,12,11,7,9,6,4] [] [] t186949 = true := by
  dsimp only [t186949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201758_ok,t201759_ok]
  decide +kernel
def t158833 : CertTree := (.branch false t187012 [(2,t187013),(3,t187014)])
theorem t158833_ok : checkTreeNode 12 85 13 [1,2,0,0,5,7,9,11,8,6,4] [] [] t158833 = true := by
  dsimp only [t158833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187012_ok,t187013_ok,t187014_ok]
  decide +kernel
def t158832 : CertTree := (.branch false t187009 [(2,t187010),(8,t187011)])
theorem t158832_ok : checkTreeNode 12 85 13 [1,2,0,9,5,7,11,8,0,6,4] [] [] t158832 = true := by
  dsimp only [t158832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187009_ok,t187010_ok,t187011_ok]
  decide +kernel
def t158831 : CertTree := (.branch false t187006 [(2,t187007),(8,t187008)])
theorem t158831_ok : checkTreeNode 12 85 13 [1,2,0,11,5,7,8,9,0,6,4] [] [] t158831 = true := by
  dsimp only [t158831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187006_ok,t187007_ok,t187008_ok]
  decide +kernel
def t158830 : CertTree := (.branch false t187003 [(2,t187004),(8,t187005)])
theorem t158830_ok : checkTreeNode 12 85 13 [1,2,0,9,5,7,8,11,0,6,4] [] [] t158830 = true := by
  dsimp only [t158830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187003_ok,t187004_ok,t187005_ok]
  decide +kernel
def t158829 : CertTree := (.advance 3 5 t187002)
theorem t158829_ok : checkTreeNode 12 85 13 [1,2,0,8,5,7,11,0,9,6,4] [] [] t158829 = true := by
  dsimp only [t158829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187002_ok]
  decide +kernel
def t158828 : CertTree := (.branch false t186999 [(2,t187000),(5,t187001)])
theorem t158828_ok : checkTreeNode 12 85 13 [1,2,0,7,5,0,11,9,8,6,4] [] [] t158828 = true := by
  dsimp only [t158828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186999_ok,t187000_ok,t187001_ok]
  decide +kernel
def t158827 : CertTree := (.branch false t186996 [(2,t186997),(5,t186998)])
theorem t158827_ok : checkTreeNode 12 85 13 [1,2,0,7,5,0,9,11,8,6,4] [] [] t158827 = true := by
  dsimp only [t158827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186996_ok,t186997_ok,t186998_ok]
  decide +kernel
def t158826 : CertTree := (.branch false t186993 [(2,t186994),(7,t186995)])
theorem t158826_ok : checkTreeNode 12 85 13 [1,2,0,7,5,11,9,0,8,6,4] [] [] t158826 = true := by
  dsimp only [t158826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186993_ok,t186994_ok,t186995_ok]
  decide +kernel
def t158825 : CertTree := (.branch false t186990 [(2,t186991),(8,t186992)])
theorem t158825_ok : checkTreeNode 12 85 13 [1,2,0,7,5,11,9,8,0,6,4] [] [] t158825 = true := by
  dsimp only [t158825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186990_ok,t186991_ok,t186992_ok]
  decide +kernel
def t158824 : CertTree := (.branch false t186987 [(2,t186988),(8,t186989)])
theorem t158824_ok : checkTreeNode 12 85 13 [1,2,0,7,5,9,11,8,0,6,4] [] [] t158824 = true := by
  dsimp only [t158824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186987_ok,t186988_ok,t186989_ok]
  decide +kernel
def t158823 : CertTree := (.branch false t186984 [(2,t186985),(8,t186986)])
theorem t158823_ok : checkTreeNode 12 85 13 [1,2,0,7,5,11,8,9,0,6,4] [] [] t158823 = true := by
  dsimp only [t158823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186984_ok,t186985_ok,t186986_ok]
  decide +kernel
def t158822 : CertTree := (.branch false t186981 [(2,t186982),(8,t186983)])
theorem t158822_ok : checkTreeNode 12 85 13 [1,2,0,7,5,9,8,11,0,6,4] [] [] t158822 = true := by
  dsimp only [t158822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186981_ok,t186982_ok,t186983_ok]
  decide +kernel
def t158757 : CertTree := (.conflictDup 3 5 8 11)
theorem t158757_ok : checkTreeNode 12 85 13 [1,2,0,5,12,9,11,8,7,6,4] [] [] t158757 = true := by
  decide +kernel
def t158756 : CertTree := (.conflictDup 2 4 8 11)
theorem t158756_ok : checkTreeNode 12 85 13 [1,2,12,5,0,9,11,8,7,6,4] [] [] t158756 = true := by
  decide +kernel
def t158755 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158755_ok : checkTreeNode 12 85 13 [1,2,0,5,0,9,11,8,7,6,4] [12] [] t158755 = true := by
  decide +kernel
def t158754 : CertTree := (.conflictDup 4 6 7 10)
theorem t158754_ok : checkTreeNode 12 85 13 [1,2,0,5,9,12,11,8,7,6,4] [] [] t158754 = true := by
  decide +kernel
def t158753 : CertTree := (.conflictDup 2 4 8 11)
theorem t158753_ok : checkTreeNode 12 85 13 [1,2,12,5,9,0,11,8,7,6,4] [] [] t158753 = true := by
  decide +kernel
def t158752 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158752_ok : checkTreeNode 12 85 13 [1,2,0,5,9,0,11,8,7,6,4] [12] [] t158752 = true := by
  decide +kernel
def t158751 : CertTree := (.conflictDup 3 6 6 9)
theorem t158751_ok : checkTreeNode 12 85 13 [1,2,0,5,9,12,8,11,7,6,4] [] [] t158751 = true := by
  decide +kernel
def t158750 : CertTree := (.conflictDup 2 4 8 11)
theorem t158750_ok : checkTreeNode 12 85 13 [1,2,12,5,9,0,8,11,7,6,4] [] [] t158750 = true := by
  decide +kernel
def t158749 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158749_ok : checkTreeNode 12 85 13 [1,2,0,5,9,0,8,11,7,6,4] [12] [] t158749 = true := by
  decide +kernel
def t158748 : CertTree := (.conflictDup 3 6 7 10)
theorem t158748_ok : checkTreeNode 12 85 13 [1,2,0,5,9,11,8,12,7,6,4] [] [] t158748 = true := by
  decide +kernel
def t158747 : CertTree := (.conflictDup 2 4 8 11)
theorem t158747_ok : checkTreeNode 12 85 13 [1,2,12,5,9,11,8,0,7,6,4] [] [] t158747 = true := by
  decide +kernel
def t158746 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158746_ok : checkTreeNode 12 85 13 [1,2,0,5,9,11,8,0,7,6,4] [12] [] t158746 = true := by
  decide +kernel
def t158745 : CertTree := (.conflictDup 3 5 8 11)
theorem t158745_ok : checkTreeNode 12 85 13 [1,2,0,5,12,8,11,9,7,6,4] [] [] t158745 = true := by
  decide +kernel
def t158744 : CertTree := (.conflictDup 2 4 8 11)
theorem t158744_ok : checkTreeNode 12 85 13 [1,2,12,5,0,8,11,9,7,6,4] [] [] t158744 = true := by
  decide +kernel
def t158743 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158743_ok : checkTreeNode 12 85 13 [1,2,0,5,0,8,11,9,7,6,4] [12] [] t158743 = true := by
  decide +kernel
def t158742 : CertTree := (.conflictDup 3 6 7 10)
theorem t158742_ok : checkTreeNode 12 85 13 [1,2,0,5,11,9,8,7,12,6,4] [] [] t158742 = true := by
  decide +kernel
def t158741 : CertTree := (.conflictDup 0 3 6 8)
theorem t158741_ok : checkTreeNode 12 85 13 [1,2,12,5,11,9,8,7,0,6,4] [] [] t158741 = true := by
  decide +kernel
def t158740 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158740_ok : checkTreeNode 12 85 13 [1,2,0,5,11,9,8,7,0,6,4] [12] [] t158740 = true := by
  decide +kernel
def t158739 : CertTree := (.conflictDup 4 6 8 11)
theorem t158739_ok : checkTreeNode 12 85 13 [1,2,0,5,9,12,8,7,11,6,4] [] [] t158739 = true := by
  decide +kernel
def t158738 : CertTree := (.conflictDup 2 4 8 10)
theorem t158738_ok : checkTreeNode 12 85 13 [1,2,12,5,9,0,8,7,11,6,4] [] [] t158738 = true := by
  decide +kernel
def t158737 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158737_ok : checkTreeNode 12 85 13 [1,2,0,5,9,0,8,7,11,6,4] [12] [] t158737 = true := by
  decide +kernel
def t158736 : CertTree := (.conflictDup 3 6 7 10)
theorem t158736_ok : checkTreeNode 12 85 13 [1,2,0,5,9,11,8,7,12,6,4] [] [] t158736 = true := by
  decide +kernel
def t158735 : CertTree := (.conflictDup 0 3 6 8)
theorem t158735_ok : checkTreeNode 12 85 13 [1,2,12,5,9,11,8,7,0,6,4] [] [] t158735 = true := by
  decide +kernel
def t158734 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158734_ok : checkTreeNode 12 85 13 [1,2,0,5,9,11,8,7,0,6,4] [12] [] t158734 = true := by
  decide +kernel
def t158733 : CertTree := (.conflictDup 3 6 8 11)
theorem t158733_ok : checkTreeNode 12 85 13 [1,2,0,5,9,8,11,7,12,6,4] [] [] t158733 = true := by
  decide +kernel
def t158732 : CertTree := (.conflictDup 2 5 5 8)
theorem t158732_ok : checkTreeNode 12 85 13 [1,2,12,5,9,8,11,7,0,6,4] [] [] t158732 = true := by
  decide +kernel
def t158731 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158731_ok : checkTreeNode 12 85 13 [1,2,0,5,9,8,11,7,0,6,4] [12] [] t158731 = true := by
  decide +kernel
def t158730 : CertTree := (.advance 3 5 t186949)
theorem t158730_ok : checkTreeNode 12 85 13 [1,2,0,5,8,12,11,7,9,6,4] [] [] t158730 = true := by
  dsimp only [t158730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186949_ok]
  decide +kernel
def t158729 : CertTree := (.conflictDup 1 4 8 11)
theorem t158729_ok : checkTreeNode 12 85 13 [1,2,12,5,8,0,11,7,9,6,4] [] [] t158729 = true := by
  decide +kernel
def t158728 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158728_ok : checkTreeNode 12 85 13 [1,2,0,5,8,0,11,7,9,6,4] [12] [] t158728 = true := by
  decide +kernel
def t158727 : CertTree := (.conflictDup 5 7 8 11)
theorem t158727_ok : checkTreeNode 12 85 13 [1,2,0,5,8,12,9,7,11,6,4] [] [] t158727 = true := by
  decide +kernel
def t158726 : CertTree := (.conflictDup 2 4 8 10)
theorem t158726_ok : checkTreeNode 12 85 13 [1,2,12,5,8,0,9,7,11,6,4] [] [] t158726 = true := by
  decide +kernel
def t158725 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158725_ok : checkTreeNode 12 85 13 [1,2,0,5,8,0,9,7,11,6,4] [12] [] t158725 = true := by
  decide +kernel
def t158724 : CertTree := (.conflictDup 4 6 7 9)
theorem t158724_ok : checkTreeNode 12 85 13 [1,2,0,5,8,11,9,7,12,6,4] [] [] t158724 = true := by
  decide +kernel
def t158723 : CertTree := (.conflictDup 1 5 5 8)
theorem t158723_ok : checkTreeNode 12 85 13 [1,2,12,5,8,11,9,7,0,6,4] [] [] t158723 = true := by
  decide +kernel
def t158722 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158722_ok : checkTreeNode 12 85 13 [1,2,0,5,8,11,9,7,0,6,4] [12] [] t158722 = true := by
  decide +kernel
def t158721 : CertTree := (.conflictDup 3 6 8 11)
theorem t158721_ok : checkTreeNode 12 85 13 [1,2,0,5,8,9,11,7,12,6,4] [] [] t158721 = true := by
  decide +kernel
def t158720 : CertTree := (.conflictDup 1 5 5 8)
theorem t158720_ok : checkTreeNode 12 85 13 [1,2,12,5,8,9,11,7,0,6,4] [] [] t158720 = true := by
  decide +kernel
def t158719 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158719_ok : checkTreeNode 12 85 13 [1,2,0,5,8,9,11,7,0,6,4] [12] [] t158719 = true := by
  decide +kernel
def t119677 : CertTree := (.conflictDup 5 7 8 11)
theorem t119677_ok : checkTreeNode 12 85 12 [1,2,0,0,5,7,11,9,8,6,4] [] [] t119677 = true := by
  decide +kernel
def t119676 : CertTree := (.conflictDup 3 6 7 10)
theorem t119676_ok : checkTreeNode 12 85 12 [1,2,0,11,5,7,0,9,8,6,4] [] [] t119676 = true := by
  decide +kernel
def t119675 : CertTree := (.conflictDup 0 3 8 10)
theorem t119675_ok : checkTreeNode 12 85 12 [1,2,11,0,5,7,0,9,8,6,4] [] [] t119675 = true := by
  decide +kernel
def t119674 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t119674_ok : checkTreeNode 12 85 12 [1,2,0,0,5,7,0,9,8,6,4] [11] [] t119674 = true := by
  decide +kernel
def t119673 : CertTree := (.advance 4 6 t158833)
theorem t119673_ok : checkTreeNode 12 85 12 [1,2,0,0,5,7,9,11,8,6,4] [] [] t119673 = true := by
  dsimp only [t119673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158833_ok]
  decide +kernel
def t119672 : CertTree := (.conflictDup 3 5 5 7)
theorem t119672_ok : checkTreeNode 12 85 12 [1,2,0,11,5,7,9,0,8,6,4] [] [] t119672 = true := by
  decide +kernel
def t119671 : CertTree := (.conflictDup 0 3 8 10)
theorem t119671_ok : checkTreeNode 12 85 12 [1,2,11,0,5,7,9,0,8,6,4] [] [] t119671 = true := by
  decide +kernel
def t119670 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t119670_ok : checkTreeNode 12 85 12 [1,2,0,0,5,7,9,0,8,6,4] [11] [] t119670 = true := by
  decide +kernel
def t119669 : CertTree := (.conflictDup 6 8 8 11)
theorem t119669_ok : checkTreeNode 12 85 12 [1,2,0,0,5,7,11,8,9,6,4] [] [] t119669 = true := by
  decide +kernel
def t119668 : CertTree := (.conflictDup 3 6 7 10)
theorem t119668_ok : checkTreeNode 12 85 12 [1,2,0,11,5,7,0,8,9,6,4] [] [] t119668 = true := by
  decide +kernel
def t119667 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t119667_ok : checkTreeNode 12 85 12 [1,2,11,0,5,7,0,8,9,6,4] [] [] t119667 = true := by
  decide +kernel
def t119666 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t119666_ok : checkTreeNode 12 85 12 [1,2,0,0,5,7,0,8,9,6,4] [11] [] t119666 = true := by
  decide +kernel
def t119665 : CertTree := (.conflictDup 4 7 8 11)
theorem t119665_ok : checkTreeNode 12 85 12 [1,2,0,0,5,7,9,8,11,6,4] [] [] t119665 = true := by
  decide +kernel
def t119664 : CertTree := (.conflictDup 3 5 5 7)
theorem t119664_ok : checkTreeNode 12 85 12 [1,2,0,11,5,7,9,8,0,6,4] [] [] t119664 = true := by
  decide +kernel
def t119663 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t119663_ok : checkTreeNode 12 85 12 [1,2,11,0,5,7,9,8,0,6,4] [] [] t119663 = true := by
  decide +kernel
def t119662 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119662_ok : checkTreeNode 12 85 12 [1,2,0,0,5,7,9,8,0,6,4] [11] [] t119662 = true := by
  decide +kernel
def t119661 : CertTree := (.conflictDup 3 6 8 11)
theorem t119661_ok : checkTreeNode 12 85 12 [1,2,0,9,5,7,0,8,11,6,4] [] [] t119661 = true := by
  decide +kernel
def t119660 : CertTree := (.advance 4 6 t158832)
theorem t119660_ok : checkTreeNode 12 85 12 [1,2,0,9,5,7,11,8,0,6,4] [] [] t119660 = true := by
  dsimp only [t119660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158832_ok]
  decide +kernel
def t119659 : CertTree := (.conflictDup 0 3 3 5)
theorem t119659_ok : checkTreeNode 12 85 12 [1,2,11,9,5,7,0,8,0,6,4] [] [] t119659 = true := by
  decide +kernel
def t119658 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119658_ok : checkTreeNode 12 85 12 [1,2,0,9,5,7,0,8,0,6,4] [11] [] t119658 = true := by
  decide +kernel
def t119657 : CertTree := (.conflictDup 6 8 8 10)
theorem t119657_ok : checkTreeNode 12 85 12 [1,2,0,0,5,7,8,9,11,6,4] [] [] t119657 = true := by
  decide +kernel
def t119656 : CertTree := (.advance 4 6 t158831)
theorem t119656_ok : checkTreeNode 12 85 12 [1,2,0,11,5,7,8,9,0,6,4] [] [] t119656 = true := by
  dsimp only [t119656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158831_ok]
  decide +kernel
def t119655 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t119655_ok : checkTreeNode 12 85 12 [1,2,11,0,5,7,8,9,0,6,4] [] [] t119655 = true := by
  decide +kernel
def t119654 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119654_ok : checkTreeNode 12 85 12 [1,2,0,0,5,7,8,9,0,6,4] [11] [] t119654 = true := by
  decide +kernel
def t119653 : CertTree := (.conflictDup 3 6 8 11)
theorem t119653_ok : checkTreeNode 12 85 12 [1,2,0,9,5,7,8,0,11,6,4] [] [] t119653 = true := by
  decide +kernel
def t119652 : CertTree := (.advance 4 6 t158830)
theorem t119652_ok : checkTreeNode 12 85 12 [1,2,0,9,5,7,8,11,0,6,4] [] [] t119652 = true := by
  dsimp only [t119652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158830_ok]
  decide +kernel
def t119651 : CertTree := (.conflictDup 2 4 4 7)
theorem t119651_ok : checkTreeNode 12 85 12 [1,2,11,9,5,7,8,0,0,6,4] [] [] t119651 = true := by
  decide +kernel
def t119650 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119650_ok : checkTreeNode 12 85 12 [1,2,0,9,5,7,8,0,0,6,4] [11] [] t119650 = true := by
  decide +kernel
def t119649 : CertTree := (.conflictDup 3 6 7 9)
theorem t119649_ok : checkTreeNode 12 85 12 [1,2,0,8,5,7,0,11,9,6,4] [] [] t119649 = true := by
  decide +kernel
def t119648 : CertTree := (.advance 4 6 t158829)
theorem t119648_ok : checkTreeNode 12 85 12 [1,2,0,8,5,7,11,0,9,6,4] [] [] t119648 = true := by
  dsimp only [t119648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158829_ok]
  decide +kernel
def t119647 : CertTree := (.conflictDup 2 4 8 11)
theorem t119647_ok : checkTreeNode 12 85 12 [1,2,11,8,5,7,0,0,9,6,4] [] [] t119647 = true := by
  decide +kernel
def t119646 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t119646_ok : checkTreeNode 12 85 12 [1,2,0,8,5,7,0,0,9,6,4] [11] [] t119646 = true := by
  decide +kernel
def t119645 : CertTree := (.conflictDup 3 6 7 9)
theorem t119645_ok : checkTreeNode 12 85 12 [1,2,0,8,5,7,0,9,11,6,4] [] [] t119645 = true := by
  decide +kernel
def t119644 : CertTree := (.conflictDup 3 6 6 8)
theorem t119644_ok : checkTreeNode 12 85 12 [1,2,0,8,5,7,11,9,0,6,4] [] [] t119644 = true := by
  decide +kernel
def t119643 : CertTree := (.conflictDup 1 3 3 5)
theorem t119643_ok : checkTreeNode 12 85 12 [1,2,11,8,5,7,0,9,0,6,4] [] [] t119643 = true := by
  decide +kernel
def t119642 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119642_ok : checkTreeNode 12 85 12 [1,2,0,8,5,7,0,9,0,6,4] [11] [] t119642 = true := by
  decide +kernel
def t119641 : CertTree := (.conflictDup 4 7 8 11)
theorem t119641_ok : checkTreeNode 12 85 12 [1,2,0,8,5,7,9,0,11,6,4] [] [] t119641 = true := by
  decide +kernel
def t119640 : CertTree := (.conflictDup 3 6 6 8)
theorem t119640_ok : checkTreeNode 12 85 12 [1,2,0,8,5,7,9,11,0,6,4] [] [] t119640 = true := by
  decide +kernel
def t119639 : CertTree := (.conflictDup 1 4 4 7)
theorem t119639_ok : checkTreeNode 12 85 12 [1,2,11,8,5,7,9,0,0,6,4] [] [] t119639 = true := by
  decide +kernel
def t119638 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119638_ok : checkTreeNode 12 85 12 [1,2,0,8,5,7,9,0,0,6,4] [11] [] t119638 = true := by
  decide +kernel
def t119637 : CertTree := (.advance 3 5 t158828)
theorem t119637_ok : checkTreeNode 12 85 12 [1,2,0,7,5,0,11,9,8,6,4] [] [] t119637 = true := by
  dsimp only [t119637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158828_ok]
  decide +kernel
def t119636 : CertTree := (.conflictDup 3 6 7 10)
theorem t119636_ok : checkTreeNode 12 85 12 [1,2,0,7,5,11,0,9,8,6,4] [] [] t119636 = true := by
  decide +kernel
def t119635 : CertTree := (.conflictDup 2 4 8 11)
theorem t119635_ok : checkTreeNode 12 85 12 [1,2,11,7,5,0,0,9,8,6,4] [] [] t119635 = true := by
  decide +kernel
def t119634 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t119634_ok : checkTreeNode 12 85 12 [1,2,0,7,5,0,0,9,8,6,4] [11] [] t119634 = true := by
  decide +kernel
def t119633 : CertTree := (.advance 3 5 t158827)
theorem t119633_ok : checkTreeNode 12 85 12 [1,2,0,7,5,0,9,11,8,6,4] [] [] t119633 = true := by
  dsimp only [t119633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158827_ok]
  decide +kernel
def t119632 : CertTree := (.advance 3 5 t158826)
theorem t119632_ok : checkTreeNode 12 85 12 [1,2,0,7,5,11,9,0,8,6,4] [] [] t119632 = true := by
  dsimp only [t119632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158826_ok]
  decide +kernel
def t119631 : CertTree := (.conflictDup 2 4 8 11)
theorem t119631_ok : checkTreeNode 12 85 12 [1,2,11,7,5,0,9,0,8,6,4] [] [] t119631 = true := by
  decide +kernel
def t119630 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t119630_ok : checkTreeNode 12 85 12 [1,2,0,7,5,0,9,0,8,6,4] [11] [] t119630 = true := by
  decide +kernel
def t119629 : CertTree := (.conflictDup 6 8 8 11)
theorem t119629_ok : checkTreeNode 12 85 12 [1,2,0,7,5,0,11,8,9,6,4] [] [] t119629 = true := by
  decide +kernel
def t119628 : CertTree := (.conflictDup 3 6 7 10)
theorem t119628_ok : checkTreeNode 12 85 12 [1,2,0,7,5,11,0,8,9,6,4] [] [] t119628 = true := by
  decide +kernel
def t119627 : CertTree := (.conflictDup 2 5 7 10)
theorem t119627_ok : checkTreeNode 12 85 12 [1,2,11,7,5,0,0,8,9,6,4] [] [] t119627 = true := by
  decide +kernel
def t119626 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t119626_ok : checkTreeNode 12 85 12 [1,2,0,7,5,0,0,8,9,6,4] [11] [] t119626 = true := by
  decide +kernel
def t119625 : CertTree := (.conflictDup 6 8 8 10)
theorem t119625_ok : checkTreeNode 12 85 12 [1,2,0,7,5,0,9,8,11,6,4] [] [] t119625 = true := by
  decide +kernel
def t119624 : CertTree := (.advance 3 5 t158825)
theorem t119624_ok : checkTreeNode 12 85 12 [1,2,0,7,5,11,9,8,0,6,4] [] [] t119624 = true := by
  dsimp only [t119624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158825_ok]
  decide +kernel
def t119623 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t119623_ok : checkTreeNode 12 85 12 [1,2,11,7,5,0,9,8,0,6,4] [] [] t119623 = true := by
  decide +kernel
def t119622 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119622_ok : checkTreeNode 12 85 12 [1,2,0,7,5,0,9,8,0,6,4] [11] [] t119622 = true := by
  decide +kernel
def t119621 : CertTree := (.conflictDup 3 6 8 11)
theorem t119621_ok : checkTreeNode 12 85 12 [1,2,0,7,5,9,0,8,11,6,4] [] [] t119621 = true := by
  decide +kernel
def t119620 : CertTree := (.advance 3 5 t158824)
theorem t119620_ok : checkTreeNode 12 85 12 [1,2,0,7,5,9,11,8,0,6,4] [] [] t119620 = true := by
  dsimp only [t119620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158824_ok]
  decide +kernel
def t119619 : CertTree := (.conflictDup 0 3 4 6)
theorem t119619_ok : checkTreeNode 12 85 12 [1,2,11,7,5,9,0,8,0,6,4] [] [] t119619 = true := by
  decide +kernel
def t119618 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119618_ok : checkTreeNode 12 85 12 [1,2,0,7,5,9,0,8,0,6,4] [11] [] t119618 = true := by
  decide +kernel
def t119617 : CertTree := (.conflictDup 6 8 8 11)
theorem t119617_ok : checkTreeNode 12 85 12 [1,2,0,7,5,0,8,11,9,6,4] [] [] t119617 = true := by
  decide +kernel
def t119616 : CertTree := (.conflictDup 5 7 8 11)
theorem t119616_ok : checkTreeNode 12 85 12 [1,2,0,7,5,11,8,0,9,6,4] [] [] t119616 = true := by
  decide +kernel
def t119615 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t119615_ok : checkTreeNode 12 85 12 [1,2,11,7,5,0,8,0,9,6,4] [] [] t119615 = true := by
  decide +kernel
def t119614 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t119614_ok : checkTreeNode 12 85 12 [1,2,0,7,5,0,8,0,9,6,4] [11] [] t119614 = true := by
  decide +kernel
def t119613 : CertTree := (.conflictDup 6 8 8 10)
theorem t119613_ok : checkTreeNode 12 85 12 [1,2,0,7,5,0,8,9,11,6,4] [] [] t119613 = true := by
  decide +kernel
def t119612 : CertTree := (.advance 3 5 t158823)
theorem t119612_ok : checkTreeNode 12 85 12 [1,2,0,7,5,11,8,9,0,6,4] [] [] t119612 = true := by
  dsimp only [t119612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158823_ok]
  decide +kernel
def t119611 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t119611_ok : checkTreeNode 12 85 12 [1,2,11,7,5,0,8,9,0,6,4] [] [] t119611 = true := by
  decide +kernel
def t119610 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119610_ok : checkTreeNode 12 85 12 [1,2,0,7,5,0,8,9,0,6,4] [11] [] t119610 = true := by
  decide +kernel
def t119609 : CertTree := (.conflictDup 3 6 8 11)
theorem t119609_ok : checkTreeNode 12 85 12 [1,2,0,7,5,9,8,0,11,6,4] [] [] t119609 = true := by
  decide +kernel
def t119608 : CertTree := (.advance 3 5 t158822)
theorem t119608_ok : checkTreeNode 12 85 12 [1,2,0,7,5,9,8,11,0,6,4] [] [] t119608 = true := by
  dsimp only [t119608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158822_ok]
  decide +kernel
def t119607 : CertTree := (.conflictDup 0 3 4 6)
theorem t119607_ok : checkTreeNode 12 85 12 [1,2,11,7,5,9,8,0,0,6,4] [] [] t119607 = true := by
  decide +kernel
def t119606 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119606_ok : checkTreeNode 12 85 12 [1,2,0,7,5,9,8,0,0,6,4] [11] [] t119606 = true := by
  decide +kernel
def t119605 : CertTree := (.conflictDup 3 6 7 9)
theorem t119605_ok : checkTreeNode 12 85 12 [1,2,0,7,5,8,0,11,9,6,4] [] [] t119605 = true := by
  decide +kernel
def t119604 : CertTree := (.conflictDup 5 7 8 11)
theorem t119604_ok : checkTreeNode 12 85 12 [1,2,0,7,5,8,11,0,9,6,4] [] [] t119604 = true := by
  decide +kernel
def t119603 : CertTree := (.conflictDup 1 3 4 6)
theorem t119603_ok : checkTreeNode 12 85 12 [1,2,11,7,5,8,0,0,9,6,4] [] [] t119603 = true := by
  decide +kernel
def t119602 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t119602_ok : checkTreeNode 12 85 12 [1,2,0,7,5,8,0,0,9,6,4] [11] [] t119602 = true := by
  decide +kernel
def t119601 : CertTree := (.conflictDup 3 6 7 9)
theorem t119601_ok : checkTreeNode 12 85 12 [1,2,0,7,5,8,0,9,11,6,4] [] [] t119601 = true := by
  decide +kernel
def t119600 : CertTree := (.conflictDup 3 6 6 8)
theorem t119600_ok : checkTreeNode 12 85 12 [1,2,0,7,5,8,11,9,0,6,4] [] [] t119600 = true := by
  decide +kernel
def t119599 : CertTree := (.conflictDup 1 3 4 6)
theorem t119599_ok : checkTreeNode 12 85 12 [1,2,11,7,5,8,0,9,0,6,4] [] [] t119599 = true := by
  decide +kernel
def t119598 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119598_ok : checkTreeNode 12 85 12 [1,2,0,7,5,8,0,9,0,6,4] [11] [] t119598 = true := by
  decide +kernel
def t119597 : CertTree := (.conflictDup 5 7 8 10)
theorem t119597_ok : checkTreeNode 12 85 12 [1,2,0,7,5,8,9,0,11,6,4] [] [] t119597 = true := by
  decide +kernel
def t119596 : CertTree := (.conflictDup 3 6 6 8)
theorem t119596_ok : checkTreeNode 12 85 12 [1,2,0,7,5,8,9,11,0,6,4] [] [] t119596 = true := by
  decide +kernel
def t119595 : CertTree := (.conflictDup 1 3 4 6)
theorem t119595_ok : checkTreeNode 12 85 12 [1,2,11,7,5,8,9,0,0,6,4] [] [] t119595 = true := by
  decide +kernel
def t119594 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119594_ok : checkTreeNode 12 85 12 [1,2,0,7,5,8,9,0,0,6,4] [11] [] t119594 = true := by
  decide +kernel
def t119563 : CertTree := (.branch false t158755 [(2,t158756),(4,t158757)])
theorem t119563_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,11,8,7,6,4] [] [] t119563 = true := by
  dsimp only [t119563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158755_ok,t158756_ok,t158757_ok]
  decide +kernel
def t119562 : CertTree := (.conflictDup 3 6 7 11)
theorem t119562_ok : checkTreeNode 12 85 12 [1,2,0,5,11,9,0,8,7,6,4] [] [] t119562 = true := by
  decide +kernel
def t119561 : CertTree := (.conflictDup 1 3 8 10)
theorem t119561_ok : checkTreeNode 12 85 12 [1,2,11,5,0,9,0,8,7,6,4] [] [] t119561 = true := by
  decide +kernel
def t119560 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119560_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,0,8,7,6,4] [11] [] t119560 = true := by
  decide +kernel
def t119559 : CertTree := (.branch false t158752 [(2,t158753),(5,t158754)])
theorem t119559_ok : checkTreeNode 12 85 12 [1,2,0,5,9,0,11,8,7,6,4] [] [] t119559 = true := by
  dsimp only [t119559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158752_ok,t158753_ok,t158754_ok]
  decide +kernel
def t119558 : CertTree := (.conflictDup 3 6 7 11)
theorem t119558_ok : checkTreeNode 12 85 12 [1,2,0,5,9,11,0,8,7,6,4] [] [] t119558 = true := by
  decide +kernel
def t119557 : CertTree := (.conflictDup 1 3 8 10)
theorem t119557_ok : checkTreeNode 12 85 12 [1,2,11,5,9,0,0,8,7,6,4] [] [] t119557 = true := by
  decide +kernel
def t119556 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t119556_ok : checkTreeNode 12 85 12 [1,2,0,5,9,0,0,8,7,6,4] [11] [] t119556 = true := by
  decide +kernel
def t119555 : CertTree := (.branch false t158749 [(2,t158750),(5,t158751)])
theorem t119555_ok : checkTreeNode 12 85 12 [1,2,0,5,9,0,8,11,7,6,4] [] [] t119555 = true := by
  dsimp only [t119555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158749_ok,t158750_ok,t158751_ok]
  decide +kernel
def t119554 : CertTree := (.branch false t158746 [(2,t158747),(7,t158748)])
theorem t119554_ok : checkTreeNode 12 85 12 [1,2,0,5,9,11,8,0,7,6,4] [] [] t119554 = true := by
  dsimp only [t119554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158746_ok,t158747_ok,t158748_ok]
  decide +kernel
def t119553 : CertTree := (.conflictDup 1 3 8 10)
theorem t119553_ok : checkTreeNode 12 85 12 [1,2,11,5,9,0,8,0,7,6,4] [] [] t119553 = true := by
  decide +kernel
def t119552 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t119552_ok : checkTreeNode 12 85 12 [1,2,0,5,9,0,8,0,7,6,4] [11] [] t119552 = true := by
  decide +kernel
def t119551 : CertTree := (.branch false t158743 [(2,t158744),(4,t158745)])
theorem t119551_ok : checkTreeNode 12 85 12 [1,2,0,5,0,8,11,9,7,6,4] [] [] t119551 = true := by
  dsimp only [t119551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158743_ok,t158744_ok,t158745_ok]
  decide +kernel
def t119550 : CertTree := (.conflictDup 3 5 7 9)
theorem t119550_ok : checkTreeNode 12 85 12 [1,2,0,5,11,8,0,9,7,6,4] [] [] t119550 = true := by
  decide +kernel
def t119549 : CertTree := (.conflictDup 1 3 8 10)
theorem t119549_ok : checkTreeNode 12 85 12 [1,2,11,5,0,8,0,9,7,6,4] [] [] t119549 = true := by
  decide +kernel
def t119548 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119548_ok : checkTreeNode 12 85 12 [1,2,0,5,0,8,0,9,7,6,4] [11] [] t119548 = true := by
  decide +kernel
def t119547 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t119547_ok : checkTreeNode 12 85 12 [1,2,0,5,0,11,9,7,8,6,4] [] [] t119547 = true := by
  decide +kernel
def t119546 : CertTree := (.conflictDup 3 5 6 8)
theorem t119546_ok : checkTreeNode 12 85 12 [1,2,0,5,11,0,9,7,8,6,4] [] [] t119546 = true := by
  decide +kernel
def t119545 : CertTree := (.conflictDup 1 4 8 11)
theorem t119545_ok : checkTreeNode 12 85 12 [1,2,11,5,0,0,9,7,8,6,4] [] [] t119545 = true := by
  decide +kernel
def t119544 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t119544_ok : checkTreeNode 12 85 12 [1,2,0,5,0,0,9,7,8,6,4] [11] [] t119544 = true := by
  decide +kernel
def t119543 : CertTree := (.conflictDup 6 8 8 11)
theorem t119543_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,11,7,8,6,4] [] [] t119543 = true := by
  decide +kernel
def t119542 : CertTree := (.conflictDup 3 6 7 11)
theorem t119542_ok : checkTreeNode 12 85 12 [1,2,0,5,11,9,0,7,8,6,4] [] [] t119542 = true := by
  decide +kernel
def t119541 : CertTree := (.conflictDup 1 4 8 11)
theorem t119541_ok : checkTreeNode 12 85 12 [1,2,11,5,0,9,0,7,8,6,4] [] [] t119541 = true := by
  decide +kernel
def t119540 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119540_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,0,7,8,6,4] [11] [] t119540 = true := by
  decide +kernel
def t119539 : CertTree := (.conflictDup 5 7 8 10)
theorem t119539_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,8,7,11,6,4] [] [] t119539 = true := by
  decide +kernel
def t119538 : CertTree := (.branch false t158740 [(2,t158741),(8,t158742)])
theorem t119538_ok : checkTreeNode 12 85 12 [1,2,0,5,11,9,8,7,0,6,4] [] [] t119538 = true := by
  dsimp only [t119538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158740_ok,t158741_ok,t158742_ok]
  decide +kernel
def t119537 : CertTree := (.dual 3 [(1,p 0x1525281a2948)] [])
theorem t119537_ok : checkTreeNode 12 85 12 [1,2,11,5,0,9,8,7,0,6,4] [] [] t119537 = true := by
  decide +kernel
def t119536 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119536_ok : checkTreeNode 12 85 12 [1,2,0,5,0,9,8,7,0,6,4] [11] [] t119536 = true := by
  decide +kernel
def t119535 : CertTree := (.branch false t158737 [(2,t158738),(5,t158739)])
theorem t119535_ok : checkTreeNode 12 85 12 [1,2,0,5,9,0,8,7,11,6,4] [] [] t119535 = true := by
  dsimp only [t119535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158737_ok,t158738_ok,t158739_ok]
  decide +kernel
def t119534 : CertTree := (.branch false t158734 [(2,t158735),(8,t158736)])
theorem t119534_ok : checkTreeNode 12 85 12 [1,2,0,5,9,11,8,7,0,6,4] [] [] t119534 = true := by
  dsimp only [t119534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158734_ok,t158735_ok,t158736_ok]
  decide +kernel
def t119533 : CertTree := (.conflictDup 0 3 3 5)
theorem t119533_ok : checkTreeNode 12 85 12 [1,2,11,5,9,0,8,7,0,6,4] [] [] t119533 = true := by
  decide +kernel
def t119532 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119532_ok : checkTreeNode 12 85 12 [1,2,0,5,9,0,8,7,0,6,4] [11] [] t119532 = true := by
  decide +kernel
def t119531 : CertTree := (.conflictDup 5 7 8 11)
theorem t119531_ok : checkTreeNode 12 85 12 [1,2,0,5,0,8,11,7,9,6,4] [] [] t119531 = true := by
  decide +kernel
def t119530 : CertTree := (.conflictDup 4 6 8 11)
theorem t119530_ok : checkTreeNode 12 85 12 [1,2,0,5,11,8,0,7,9,6,4] [] [] t119530 = true := by
  decide +kernel
def t119529 : CertTree := (.conflictDup 0 4 8 11)
theorem t119529_ok : checkTreeNode 12 85 12 [1,2,11,5,0,8,0,7,9,6,4] [] [] t119529 = true := by
  decide +kernel
def t119528 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119528_ok : checkTreeNode 12 85 12 [1,2,0,5,0,8,0,7,9,6,4] [11] [] t119528 = true := by
  decide +kernel
def t119527 : CertTree := (.conflictDup 5 7 8 10)
theorem t119527_ok : checkTreeNode 12 85 12 [1,2,0,5,0,8,9,7,11,6,4] [] [] t119527 = true := by
  decide +kernel
def t119526 : CertTree := (.conflictDup 3 5 6 8)
theorem t119526_ok : checkTreeNode 12 85 12 [1,2,0,5,11,8,9,7,0,6,4] [] [] t119526 = true := by
  decide +kernel
def t119525 : CertTree := (.conflictDup 2 4 6 8)
theorem t119525_ok : checkTreeNode 12 85 12 [1,2,11,5,0,8,9,7,0,6,4] [] [] t119525 = true := by
  decide +kernel
def t119524 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119524_ok : checkTreeNode 12 85 12 [1,2,0,5,0,8,9,7,0,6,4] [11] [] t119524 = true := by
  decide +kernel
def t119523 : CertTree := (.conflictDup 4 6 8 10)
theorem t119523_ok : checkTreeNode 12 85 12 [1,2,0,5,9,8,0,7,11,6,4] [] [] t119523 = true := by
  decide +kernel
def t119522 : CertTree := (.branch false t158731 [(2,t158732),(8,t158733)])
theorem t119522_ok : checkTreeNode 12 85 12 [1,2,0,5,9,8,11,7,0,6,4] [] [] t119522 = true := by
  dsimp only [t119522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158731_ok,t158732_ok,t158733_ok]
  decide +kernel
def t119521 : CertTree := (.conflictDup 0 3 3 5)
theorem t119521_ok : checkTreeNode 12 85 12 [1,2,11,5,9,8,0,7,0,6,4] [] [] t119521 = true := by
  decide +kernel
def t119520 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119520_ok : checkTreeNode 12 85 12 [1,2,0,5,9,8,0,7,0,6,4] [11] [] t119520 = true := by
  decide +kernel
def t119519 : CertTree := (.branch false t158728 [(2,t158729),(5,t158730)])
theorem t119519_ok : checkTreeNode 12 85 12 [1,2,0,5,8,0,11,7,9,6,4] [] [] t119519 = true := by
  dsimp only [t119519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158728_ok,t158729_ok,t158730_ok]
  decide +kernel
def t119518 : CertTree := (.conflictDup 4 6 8 11)
theorem t119518_ok : checkTreeNode 12 85 12 [1,2,0,5,8,11,0,7,9,6,4] [] [] t119518 = true := by
  decide +kernel
def t119517 : CertTree := (.conflictDup 0 4 8 11)
theorem t119517_ok : checkTreeNode 12 85 12 [1,2,11,5,8,0,0,7,9,6,4] [] [] t119517 = true := by
  decide +kernel
def t119516 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t119516_ok : checkTreeNode 12 85 12 [1,2,0,5,8,0,0,7,9,6,4] [11] [] t119516 = true := by
  decide +kernel
def t119515 : CertTree := (.branch false t158725 [(2,t158726),(5,t158727)])
theorem t119515_ok : checkTreeNode 12 85 12 [1,2,0,5,8,0,9,7,11,6,4] [] [] t119515 = true := by
  dsimp only [t119515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158725_ok,t158726_ok,t158727_ok]
  decide +kernel
def t119514 : CertTree := (.branch false t158722 [(2,t158723),(8,t158724)])
theorem t119514_ok : checkTreeNode 12 85 12 [1,2,0,5,8,11,9,7,0,6,4] [] [] t119514 = true := by
  dsimp only [t119514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158722_ok,t158723_ok,t158724_ok]
  decide +kernel
def t119513 : CertTree := (.conflictDup 2 4 6 8)
theorem t119513_ok : checkTreeNode 12 85 12 [1,2,11,5,8,0,9,7,0,6,4] [] [] t119513 = true := by
  decide +kernel
def t119512 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119512_ok : checkTreeNode 12 85 12 [1,2,0,5,8,0,9,7,0,6,4] [11] [] t119512 = true := by
  decide +kernel
def t119511 : CertTree := (.conflictDup 4 6 8 10)
theorem t119511_ok : checkTreeNode 12 85 12 [1,2,0,5,8,9,0,7,11,6,4] [] [] t119511 = true := by
  decide +kernel
def t119510 : CertTree := (.branch false t158719 [(2,t158720),(8,t158721)])
theorem t119510_ok : checkTreeNode 12 85 12 [1,2,0,5,8,9,11,7,0,6,4] [] [] t119510 = true := by
  dsimp only [t119510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158719_ok,t158720_ok,t158721_ok]
  decide +kernel
def t119509 : CertTree := (.conflictDup 1 3 3 5)
theorem t119509_ok : checkTreeNode 12 85 12 [1,2,11,5,8,9,0,7,0,6,4] [] [] t119509 = true := by
  decide +kernel
def t119508 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119508_ok : checkTreeNode 12 85 12 [1,2,0,5,8,9,0,7,0,6,4] [11] [] t119508 = true := by
  decide +kernel
def t82008 : CertTree := (.branch false t119674 [(2,t119675),(3,t119676),(6,t119677)])
theorem t82008_ok : checkTreeNode 12 85 11 [1,2,0,0,5,7,0,9,8,6,4] [] [] t82008 = true := by
  dsimp only [t82008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119674_ok,t119675_ok,t119676_ok,t119677_ok]
  decide +kernel
def t82007 : CertTree := (.branch false t119670 [(2,t119671),(3,t119672),(7,t119673)])
theorem t82007_ok : checkTreeNode 12 85 11 [1,2,0,0,5,7,9,0,8,6,4] [] [] t82007 = true := by
  dsimp only [t82007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119670_ok,t119671_ok,t119672_ok,t119673_ok]
  decide +kernel
def t82006 : CertTree := (.branch false t119666 [(2,t119667),(3,t119668),(6,t119669)])
theorem t82006_ok : checkTreeNode 12 85 11 [1,2,0,0,5,7,0,8,9,6,4] [] [] t82006 = true := by
  dsimp only [t82006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119666_ok,t119667_ok,t119668_ok,t119669_ok]
  decide +kernel
def t82005 : CertTree := (.branch false t119662 [(2,t119663),(3,t119664),(8,t119665)])
theorem t82005_ok : checkTreeNode 12 85 11 [1,2,0,0,5,7,9,8,0,6,4] [] [] t82005 = true := by
  dsimp only [t82005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119662_ok,t119663_ok,t119664_ok,t119665_ok]
  decide +kernel
def t82004 : CertTree := (.branch false t119658 [(2,t119659),(6,t119660),(8,t119661)])
theorem t82004_ok : checkTreeNode 12 85 11 [1,2,0,9,5,7,0,8,0,6,4] [] [] t82004 = true := by
  dsimp only [t82004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119658_ok,t119659_ok,t119660_ok,t119661_ok]
  decide +kernel
def t82003 : CertTree := (.branch false t119654 [(2,t119655),(3,t119656),(8,t119657)])
theorem t82003_ok : checkTreeNode 12 85 11 [1,2,0,0,5,7,8,9,0,6,4] [] [] t82003 = true := by
  dsimp only [t82003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119654_ok,t119655_ok,t119656_ok,t119657_ok]
  decide +kernel
def t82002 : CertTree := (.branch false t119650 [(2,t119651),(7,t119652),(8,t119653)])
theorem t82002_ok : checkTreeNode 12 85 11 [1,2,0,9,5,7,8,0,0,6,4] [] [] t82002 = true := by
  dsimp only [t82002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119650_ok,t119651_ok,t119652_ok,t119653_ok]
  decide +kernel
def t82001 : CertTree := (.branch false t119646 [(2,t119647),(6,t119648),(7,t119649)])
theorem t82001_ok : checkTreeNode 12 85 11 [1,2,0,8,5,7,0,0,9,6,4] [] [] t82001 = true := by
  dsimp only [t82001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119646_ok,t119647_ok,t119648_ok,t119649_ok]
  decide +kernel
def t82000 : CertTree := (.branch false t119642 [(2,t119643),(6,t119644),(8,t119645)])
theorem t82000_ok : checkTreeNode 12 85 11 [1,2,0,8,5,7,0,9,0,6,4] [] [] t82000 = true := by
  dsimp only [t82000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119642_ok,t119643_ok,t119644_ok,t119645_ok]
  decide +kernel
def t81999 : CertTree := (.branch false t119638 [(2,t119639),(7,t119640),(8,t119641)])
theorem t81999_ok : checkTreeNode 12 85 11 [1,2,0,8,5,7,9,0,0,6,4] [] [] t81999 = true := by
  dsimp only [t81999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119638_ok,t119639_ok,t119640_ok,t119641_ok]
  decide +kernel
def t81998 : CertTree := (.branch false t119634 [(2,t119635),(5,t119636),(6,t119637)])
theorem t81998_ok : checkTreeNode 12 85 11 [1,2,0,7,5,0,0,9,8,6,4] [] [] t81998 = true := by
  dsimp only [t81998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119634_ok,t119635_ok,t119636_ok,t119637_ok]
  decide +kernel
def t81997 : CertTree := (.branch false t119630 [(2,t119631),(5,t119632),(7,t119633)])
theorem t81997_ok : checkTreeNode 12 85 11 [1,2,0,7,5,0,9,0,8,6,4] [] [] t81997 = true := by
  dsimp only [t81997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119630_ok,t119631_ok,t119632_ok,t119633_ok]
  decide +kernel
def t81996 : CertTree := (.branch false t119626 [(2,t119627),(5,t119628),(6,t119629)])
theorem t81996_ok : checkTreeNode 12 85 11 [1,2,0,7,5,0,0,8,9,6,4] [] [] t81996 = true := by
  dsimp only [t81996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119626_ok,t119627_ok,t119628_ok,t119629_ok]
  decide +kernel
def t81995 : CertTree := (.branch false t119622 [(2,t119623),(5,t119624),(8,t119625)])
theorem t81995_ok : checkTreeNode 12 85 11 [1,2,0,7,5,0,9,8,0,6,4] [] [] t81995 = true := by
  dsimp only [t81995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119622_ok,t119623_ok,t119624_ok,t119625_ok]
  decide +kernel
def t81994 : CertTree := (.branch false t119618 [(2,t119619),(6,t119620),(8,t119621)])
theorem t81994_ok : checkTreeNode 12 85 11 [1,2,0,7,5,9,0,8,0,6,4] [] [] t81994 = true := by
  dsimp only [t81994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119618_ok,t119619_ok,t119620_ok,t119621_ok]
  decide +kernel
def t81993 : CertTree := (.branch false t119614 [(2,t119615),(5,t119616),(7,t119617)])
theorem t81993_ok : checkTreeNode 12 85 11 [1,2,0,7,5,0,8,0,9,6,4] [] [] t81993 = true := by
  dsimp only [t81993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119614_ok,t119615_ok,t119616_ok,t119617_ok]
  decide +kernel
def t81992 : CertTree := (.branch false t119610 [(2,t119611),(5,t119612),(8,t119613)])
theorem t81992_ok : checkTreeNode 12 85 11 [1,2,0,7,5,0,8,9,0,6,4] [] [] t81992 = true := by
  dsimp only [t81992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119610_ok,t119611_ok,t119612_ok,t119613_ok]
  decide +kernel
def t81991 : CertTree := (.branch false t119606 [(2,t119607),(7,t119608),(8,t119609)])
theorem t81991_ok : checkTreeNode 12 85 11 [1,2,0,7,5,9,8,0,0,6,4] [] [] t81991 = true := by
  dsimp only [t81991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119606_ok,t119607_ok,t119608_ok,t119609_ok]
  decide +kernel
def t81990 : CertTree := (.branch false t119602 [(2,t119603),(6,t119604),(7,t119605)])
theorem t81990_ok : checkTreeNode 12 85 11 [1,2,0,7,5,8,0,0,9,6,4] [] [] t81990 = true := by
  dsimp only [t81990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119602_ok,t119603_ok,t119604_ok,t119605_ok]
  decide +kernel
def t81989 : CertTree := (.branch false t119598 [(2,t119599),(6,t119600),(8,t119601)])
theorem t81989_ok : checkTreeNode 12 85 11 [1,2,0,7,5,8,0,9,0,6,4] [] [] t81989 = true := by
  dsimp only [t81989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119598_ok,t119599_ok,t119600_ok,t119601_ok]
  decide +kernel
def t81988 : CertTree := (.branch false t119594 [(2,t119595),(7,t119596),(8,t119597)])
theorem t81988_ok : checkTreeNode 12 85 11 [1,2,0,7,5,8,9,0,0,6,4] [] [] t81988 = true := by
  dsimp only [t81988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119594_ok,t119595_ok,t119596_ok,t119597_ok]
  decide +kernel
def t81711 : CertTree := (.branch false t119560 [(2,t119561),(4,t119562),(6,t119563)])
theorem t81711_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,0,8,7,6,4] [] [] t81711 = true := by
  dsimp only [t81711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119560_ok,t119561_ok,t119562_ok,t119563_ok]
  decide +kernel
def t81710 : CertTree := (.branch false t119556 [(2,t119557),(5,t119558),(6,t119559)])
theorem t81710_ok : checkTreeNode 12 85 11 [1,2,0,5,9,0,0,8,7,6,4] [] [] t81710 = true := by
  dsimp only [t81710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119556_ok,t119557_ok,t119558_ok,t119559_ok]
  decide +kernel
def t81709 : CertTree := (.branch false t119552 [(2,t119553),(5,t119554),(7,t119555)])
theorem t81709_ok : checkTreeNode 12 85 11 [1,2,0,5,9,0,8,0,7,6,4] [] [] t81709 = true := by
  dsimp only [t81709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119552_ok,t119553_ok,t119554_ok,t119555_ok]
  decide +kernel
def t81708 : CertTree := (.branch false t119548 [(2,t119549),(4,t119550),(6,t119551)])
theorem t81708_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,0,9,7,6,4] [] [] t81708 = true := by
  dsimp only [t81708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119548_ok,t119549_ok,t119550_ok,t119551_ok]
  decide +kernel
def t81707 : CertTree := (.branch false t119544 [(2,t119545),(4,t119546),(5,t119547)])
theorem t81707_ok : checkTreeNode 12 85 11 [1,2,0,5,0,0,9,7,8,6,4] [] [] t81707 = true := by
  dsimp only [t81707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119544_ok,t119545_ok,t119546_ok,t119547_ok]
  decide +kernel
def t81706 : CertTree := (.branch false t119540 [(2,t119541),(4,t119542),(6,t119543)])
theorem t81706_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,0,7,8,6,4] [] [] t81706 = true := by
  dsimp only [t81706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119540_ok,t119541_ok,t119542_ok,t119543_ok]
  decide +kernel
def t81705 : CertTree := (.branch false t119536 [(2,t119537),(4,t119538),(8,t119539)])
theorem t81705_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,8,7,0,6,4] [] [] t81705 = true := by
  dsimp only [t81705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119536_ok,t119537_ok,t119538_ok,t119539_ok]
  decide +kernel
def t81704 : CertTree := (.branch false t119532 [(2,t119533),(5,t119534),(8,t119535)])
theorem t81704_ok : checkTreeNode 12 85 11 [1,2,0,5,9,0,8,7,0,6,4] [] [] t81704 = true := by
  dsimp only [t81704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119532_ok,t119533_ok,t119534_ok,t119535_ok]
  decide +kernel
def t81703 : CertTree := (.branch false t119528 [(2,t119529),(4,t119530),(6,t119531)])
theorem t81703_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,0,7,9,6,4] [] [] t81703 = true := by
  dsimp only [t81703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119528_ok,t119529_ok,t119530_ok,t119531_ok]
  decide +kernel
def t81702 : CertTree := (.branch false t119524 [(2,t119525),(4,t119526),(8,t119527)])
theorem t81702_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,9,7,0,6,4] [] [] t81702 = true := by
  dsimp only [t81702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119524_ok,t119525_ok,t119526_ok,t119527_ok]
  decide +kernel
def t81701 : CertTree := (.branch false t119520 [(2,t119521),(6,t119522),(8,t119523)])
theorem t81701_ok : checkTreeNode 12 85 11 [1,2,0,5,9,8,0,7,0,6,4] [] [] t81701 = true := by
  dsimp only [t81701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119520_ok,t119521_ok,t119522_ok,t119523_ok]
  decide +kernel
def t81700 : CertTree := (.branch false t119516 [(2,t119517),(5,t119518),(6,t119519)])
theorem t81700_ok : checkTreeNode 12 85 11 [1,2,0,5,8,0,0,7,9,6,4] [] [] t81700 = true := by
  dsimp only [t81700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119516_ok,t119517_ok,t119518_ok,t119519_ok]
  decide +kernel
def t81699 : CertTree := (.branch false t119512 [(2,t119513),(5,t119514),(8,t119515)])
theorem t81699_ok : checkTreeNode 12 85 11 [1,2,0,5,8,0,9,7,0,6,4] [] [] t81699 = true := by
  dsimp only [t81699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119512_ok,t119513_ok,t119514_ok,t119515_ok]
  decide +kernel
def t81698 : CertTree := (.branch false t119508 [(2,t119509),(6,t119510),(8,t119511)])
theorem t81698_ok : checkTreeNode 12 85 11 [1,2,0,5,8,9,0,7,0,6,4] [] [] t81698 = true := by
  dsimp only [t81698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119508_ok,t119509_ok,t119510_ok,t119511_ok]
  decide +kernel
def t46198 : CertTree := (.advance 9 11 t82008)
theorem t46198_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,0,9,8,6,4] [] [] t46198 = true := by
  dsimp only [t46198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82008_ok]
  decide +kernel
def t46197 : CertTree := (.advance 9 11 t82007)
theorem t46197_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,9,0,8,6,4] [] [] t46197 = true := by
  dsimp only [t46197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82007_ok]
  decide +kernel
def t46196 : CertTree := (.conflictDup 3 5 8 10)
theorem t46196_ok : checkTreeNode 12 85 10 [1,2,0,9,5,7,0,0,8,6,4] [] [] t46196 = true := by
  decide +kernel
def t46195 : CertTree := (.conflictDup 0 3 4 6)
theorem t46195_ok : checkTreeNode 12 85 10 [1,2,9,0,5,7,0,0,8,6,4] [] [] t46195 = true := by
  decide +kernel
def t46194 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t46194_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,0,0,8,6,4] [9] [] t46194 = true := by
  decide +kernel
def t46193 : CertTree := (.advance 9 11 t82006)
theorem t46193_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,0,8,9,6,4] [] [] t46193 = true := by
  dsimp only [t46193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82006_ok]
  decide +kernel
def t46192 : CertTree := (.advance 9 11 t82005)
theorem t46192_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,9,8,0,6,4] [] [] t46192 = true := by
  dsimp only [t46192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82005_ok]
  decide +kernel
def t46191 : CertTree := (.advance 9 11 t82004)
theorem t46191_ok : checkTreeNode 12 85 10 [1,2,0,9,5,7,0,8,0,6,4] [] [] t46191 = true := by
  dsimp only [t46191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82004_ok]
  decide +kernel
def t46190 : CertTree := (.conflictDup 0 3 4 6)
theorem t46190_ok : checkTreeNode 12 85 10 [1,2,9,0,5,7,0,8,0,6,4] [] [] t46190 = true := by
  decide +kernel
def t46189 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t46189_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,0,8,0,6,4] [9] [] t46189 = true := by
  decide +kernel
def t46188 : CertTree := (.conflictDup 5 7 8 10)
theorem t46188_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,8,0,9,6,4] [] [] t46188 = true := by
  decide +kernel
def t46187 : CertTree := (.advance 9 11 t82003)
theorem t46187_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,8,9,0,6,4] [] [] t46187 = true := by
  dsimp only [t46187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82003_ok]
  decide +kernel
def t46186 : CertTree := (.advance 9 11 t82002)
theorem t46186_ok : checkTreeNode 12 85 10 [1,2,0,9,5,7,8,0,0,6,4] [] [] t46186 = true := by
  dsimp only [t46186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82002_ok]
  decide +kernel
def t46185 : CertTree := (.conflictDup 0 3 4 6)
theorem t46185_ok : checkTreeNode 12 85 10 [1,2,9,0,5,7,8,0,0,6,4] [] [] t46185 = true := by
  decide +kernel
def t46184 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t46184_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,8,0,0,6,4] [9] [] t46184 = true := by
  decide +kernel
def t46183 : CertTree := (.advance 9 11 t82001)
theorem t46183_ok : checkTreeNode 12 85 10 [1,2,0,8,5,7,0,0,9,6,4] [] [] t46183 = true := by
  dsimp only [t46183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82001_ok]
  decide +kernel
def t46182 : CertTree := (.advance 9 11 t82000)
theorem t46182_ok : checkTreeNode 12 85 10 [1,2,0,8,5,7,0,9,0,6,4] [] [] t46182 = true := by
  dsimp only [t46182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82000_ok]
  decide +kernel
def t46181 : CertTree := (.advance 9 11 t81999)
theorem t46181_ok : checkTreeNode 12 85 10 [1,2,0,8,5,7,9,0,0,6,4] [] [] t46181 = true := by
  dsimp only [t46181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81999_ok]
  decide +kernel
def t46180 : CertTree := (.conflictDup 0 3 4 6)
theorem t46180_ok : checkTreeNode 12 85 10 [1,2,9,8,5,7,0,0,0,6,4] [] [] t46180 = true := by
  decide +kernel
def t46179 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t46179_ok : checkTreeNode 12 85 10 [1,2,0,8,5,7,0,0,0,6,4] [9] [] t46179 = true := by
  decide +kernel
def t46178 : CertTree := (.advance 9 11 t81998)
theorem t46178_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,0,9,8,6,4] [] [] t46178 = true := by
  dsimp only [t46178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81998_ok]
  decide +kernel
def t46177 : CertTree := (.advance 9 11 t81997)
theorem t46177_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,9,0,8,6,4] [] [] t46177 = true := by
  dsimp only [t46177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81997_ok]
  decide +kernel
def t46176 : CertTree := (.conflictDup 4 6 8 10)
theorem t46176_ok : checkTreeNode 12 85 10 [1,2,0,7,5,9,0,0,8,6,4] [] [] t46176 = true := by
  decide +kernel
def t46175 : CertTree := (.conflictDup 1 4 8 11)
theorem t46175_ok : checkTreeNode 12 85 10 [1,2,9,7,5,0,0,0,8,6,4] [] [] t46175 = true := by
  decide +kernel
def t46174 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t46174_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,0,0,8,6,4] [9] [] t46174 = true := by
  decide +kernel
def t46173 : CertTree := (.advance 9 11 t81996)
theorem t46173_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,0,8,9,6,4] [] [] t46173 = true := by
  dsimp only [t46173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81996_ok]
  decide +kernel
def t46172 : CertTree := (.advance 9 11 t81995)
theorem t46172_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,9,8,0,6,4] [] [] t46172 = true := by
  dsimp only [t46172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81995_ok]
  decide +kernel
def t46171 : CertTree := (.advance 9 11 t81994)
theorem t46171_ok : checkTreeNode 12 85 10 [1,2,0,7,5,9,0,8,0,6,4] [] [] t46171 = true := by
  dsimp only [t46171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81994_ok]
  decide +kernel
def t46170 : CertTree := (.conflictDup 0 3 3 5)
theorem t46170_ok : checkTreeNode 12 85 10 [1,2,9,7,5,0,0,8,0,6,4] [] [] t46170 = true := by
  decide +kernel
def t46169 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t46169_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,0,8,0,6,4] [9] [] t46169 = true := by
  decide +kernel
def t46168 : CertTree := (.advance 9 11 t81993)
theorem t46168_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,8,0,9,6,4] [] [] t46168 = true := by
  dsimp only [t46168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81993_ok]
  decide +kernel
def t46167 : CertTree := (.advance 9 11 t81992)
theorem t46167_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,8,9,0,6,4] [] [] t46167 = true := by
  dsimp only [t46167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81992_ok]
  decide +kernel
def t46166 : CertTree := (.advance 9 11 t81991)
theorem t46166_ok : checkTreeNode 12 85 10 [1,2,0,7,5,9,8,0,0,6,4] [] [] t46166 = true := by
  dsimp only [t46166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81991_ok]
  decide +kernel
def t46165 : CertTree := (.conflictDup 0 3 3 5)
theorem t46165_ok : checkTreeNode 12 85 10 [1,2,9,7,5,0,8,0,0,6,4] [] [] t46165 = true := by
  decide +kernel
def t46164 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t46164_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,8,0,0,6,4] [9] [] t46164 = true := by
  decide +kernel
def t46163 : CertTree := (.advance 9 11 t81990)
theorem t46163_ok : checkTreeNode 12 85 10 [1,2,0,7,5,8,0,0,9,6,4] [] [] t46163 = true := by
  dsimp only [t46163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81990_ok]
  decide +kernel
def t46162 : CertTree := (.advance 9 11 t81989)
theorem t46162_ok : checkTreeNode 12 85 10 [1,2,0,7,5,8,0,9,0,6,4] [] [] t46162 = true := by
  dsimp only [t46162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81989_ok]
  decide +kernel
def t46161 : CertTree := (.advance 9 11 t81988)
theorem t46161_ok : checkTreeNode 12 85 10 [1,2,0,7,5,8,9,0,0,6,4] [] [] t46161 = true := by
  dsimp only [t46161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81988_ok]
  decide +kernel
def t46160 : CertTree := (.conflictDup 0 3 3 5)
theorem t46160_ok : checkTreeNode 12 85 10 [1,2,9,7,5,8,0,0,0,6,4] [] [] t46160 = true := by
  decide +kernel
def t46159 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t46159_ok : checkTreeNode 12 85 10 [1,2,0,7,5,8,0,0,0,6,4] [9] [] t46159 = true := by
  decide +kernel
def t45898 : CertTree := (.conflictDup 6 8 8 11)
theorem t45898_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,9,8,7,6,4] [] [] t45898 = true := by
  decide +kernel
def t45897 : CertTree := (.advance 9 11 t81711)
theorem t45897_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,0,8,7,6,4] [] [] t45897 = true := by
  dsimp only [t45897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81711_ok]
  decide +kernel
def t45896 : CertTree := (.advance 9 11 t81710)
theorem t45896_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,0,8,7,6,4] [] [] t45896 = true := by
  dsimp only [t45896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81710_ok]
  decide +kernel
def t45895 : CertTree := (.conflictDup 0 4 8 11)
theorem t45895_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,0,8,7,6,4] [] [] t45895 = true := by
  decide +kernel
def t45894 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t45894_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,0,8,7,6,4] [9] [] t45894 = true := by
  decide +kernel
def t45893 : CertTree := (.conflictDup 6 8 8 11)
theorem t45893_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,8,9,7,6,4] [] [] t45893 = true := by
  decide +kernel
def t45892 : CertTree := (.conflictDup 5 7 8 11)
theorem t45892_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,8,0,7,6,4] [] [] t45892 = true := by
  decide +kernel
def t45891 : CertTree := (.advance 9 11 t81709)
theorem t45891_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,8,0,7,6,4] [] [] t45891 = true := by
  dsimp only [t45891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81709_ok]
  decide +kernel
def t45890 : CertTree := (.conflictDup 0 4 8 11)
theorem t45890_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,8,0,7,6,4] [] [] t45890 = true := by
  decide +kernel
def t45889 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t45889_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,8,0,7,6,4] [9] [] t45889 = true := by
  decide +kernel
def t45888 : CertTree := (.advance 9 11 t81708)
theorem t45888_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,9,7,6,4] [] [] t45888 = true := by
  dsimp only [t45888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81708_ok]
  decide +kernel
def t45887 : CertTree := (.conflictDup 5 7 8 11)
theorem t45887_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,9,0,7,6,4] [] [] t45887 = true := by
  decide +kernel
def t45886 : CertTree := (.conflictDup 4 6 8 11)
theorem t45886_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,0,0,7,6,4] [] [] t45886 = true := by
  decide +kernel
def t45885 : CertTree := (.conflictDup 0 4 8 11)
theorem t45885_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,0,0,7,6,4] [] [] t45885 = true := by
  decide +kernel
def t45884 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t45884_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,0,7,6,4] [9] [] t45884 = true := by
  decide +kernel
def t45883 : CertTree := (.advance 9 11 t81707)
theorem t45883_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,9,7,8,6,4] [] [] t45883 = true := by
  dsimp only [t45883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81707_ok]
  decide +kernel
def t45882 : CertTree := (.advance 9 11 t81706)
theorem t45882_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,0,7,8,6,4] [] [] t45882 = true := by
  dsimp only [t45882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81706_ok]
  decide +kernel
def t45881 : CertTree := (.conflictDup 3 5 8 10)
theorem t45881_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,0,7,8,6,4] [] [] t45881 = true := by
  decide +kernel
def t45880 : CertTree := (.conflictDup 2 4 8 10)
theorem t45880_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,0,7,8,6,4] [] [] t45880 = true := by
  decide +kernel
def t45879 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t45879_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,0,7,8,6,4] [9] [] t45879 = true := by
  decide +kernel
def t45878 : CertTree := (.conflictDup 6 8 8 10)
theorem t45878_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,8,7,9,6,4] [] [] t45878 = true := by
  decide +kernel
def t45877 : CertTree := (.advance 9 11 t81705)
theorem t45877_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,8,7,0,6,4] [] [] t45877 = true := by
  dsimp only [t45877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81705_ok]
  decide +kernel
def t45876 : CertTree := (.advance 9 11 t81704)
theorem t45876_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,8,7,0,6,4] [] [] t45876 = true := by
  dsimp only [t45876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81704_ok]
  decide +kernel
def t45875 : CertTree := (.dual 10000 [(64,p 0x5cb4a04a4e44f18a40c51852882942),(1019,p 0x172d281293913c62902946),(63,p 0x1725281293913c62902946),(128,p 0x5c94a089e2948),(382,p 0xb4a479a2948),(446,p 0x25291a314a),(382,p 0x1a294a)] [])
theorem t45875_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,8,7,0,6,4] [] [] t45875 = true := by
  decide +kernel
def t45874 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t45874_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,8,7,0,6,4] [9] [] t45874 = true := by
  decide +kernel
def t45873 : CertTree := (.advance 9 11 t81703)
theorem t45873_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,7,9,6,4] [] [] t45873 = true := by
  dsimp only [t45873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81703_ok]
  decide +kernel
def t45872 : CertTree := (.advance 9 11 t81702)
theorem t45872_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,9,7,0,6,4] [] [] t45872 = true := by
  dsimp only [t45872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81702_ok]
  decide +kernel
def t45871 : CertTree := (.advance 9 11 t81701)
theorem t45871_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,0,7,0,6,4] [] [] t45871 = true := by
  dsimp only [t45871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81701_ok]
  decide +kernel
def t45870 : CertTree := (.dual 3 [(1,p 0x1694911ce61a2948)] [])
theorem t45870_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,0,7,0,6,4] [] [] t45870 = true := by
  decide +kernel
def t45869 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t45869_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,0,7,0,6,4] [9] [] t45869 = true := by
  decide +kernel
def t45868 : CertTree := (.advance 9 11 t81700)
theorem t45868_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,0,7,9,6,4] [] [] t45868 = true := by
  dsimp only [t45868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81700_ok]
  decide +kernel
def t45867 : CertTree := (.advance 9 11 t81699)
theorem t45867_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,9,7,0,6,4] [] [] t45867 = true := by
  dsimp only [t45867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81699_ok]
  decide +kernel
def t45866 : CertTree := (.advance 9 11 t81698)
theorem t45866_ok : checkTreeNode 12 85 10 [1,2,0,5,8,9,0,7,0,6,4] [] [] t45866 = true := by
  dsimp only [t45866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81698_ok]
  decide +kernel
def t45865 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t45865_ok : checkTreeNode 12 85 10 [1,2,9,5,8,0,0,7,0,6,4] [] [] t45865 = true := by
  decide +kernel
def t45864 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t45864_ok : checkTreeNode 12 85 10 [1,2,0,5,8,0,0,7,0,6,4] [9] [] t45864 = true := by
  decide +kernel
def t23492 : CertTree := (.branch false t46194 [(2,t46195),(3,t46196),(6,t46197),(7,t46198)])
theorem t23492_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,0,0,8,6,4] [] [] t23492 = true := by
  dsimp only [t23492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46194_ok,t46195_ok,t46196_ok,t46197_ok,t46198_ok]
  decide +kernel
def t23491 : CertTree := (.branch false t46189 [(2,t46190),(3,t46191),(6,t46192),(8,t46193)])
theorem t23491_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,0,8,0,6,4] [] [] t23491 = true := by
  dsimp only [t23491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46189_ok,t46190_ok,t46191_ok,t46192_ok,t46193_ok]
  decide +kernel
def t23490 : CertTree := (.branch false t46184 [(2,t46185),(3,t46186),(7,t46187),(8,t46188)])
theorem t23490_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,8,0,0,6,4] [] [] t23490 = true := by
  dsimp only [t23490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46184_ok,t46185_ok,t46186_ok,t46187_ok,t46188_ok]
  decide +kernel
def t23489 : CertTree := (.branch false t46179 [(2,t46180),(6,t46181),(7,t46182),(8,t46183)])
theorem t23489_ok : checkTreeNode 12 85 9 [1,2,0,8,5,7,0,0,0,6,4] [] [] t23489 = true := by
  dsimp only [t23489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46179_ok,t46180_ok,t46181_ok,t46182_ok,t46183_ok]
  decide +kernel
def t23488 : CertTree := (.conflictDup 1 3 9 11)
theorem t23488_ok : checkTreeNode 12 85 9 [1,2,8,0,5,7,0,0,0,6,4] [] [] t23488 = true := by
  decide +kernel
def t23487 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t23487_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,0,0,0,6,4] [8] [] t23487 = true := by
  decide +kernel
def t23486 : CertTree := (.branch false t46174 [(2,t46175),(5,t46176),(6,t46177),(7,t46178)])
theorem t23486_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,0,0,8,6,4] [] [] t23486 = true := by
  dsimp only [t23486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46174_ok,t46175_ok,t46176_ok,t46177_ok,t46178_ok]
  decide +kernel
def t23485 : CertTree := (.branch false t46169 [(2,t46170),(5,t46171),(6,t46172),(8,t46173)])
theorem t23485_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,0,8,0,6,4] [] [] t23485 = true := by
  dsimp only [t23485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46169_ok,t46170_ok,t46171_ok,t46172_ok,t46173_ok]
  decide +kernel
def t23484 : CertTree := (.branch false t46164 [(2,t46165),(5,t46166),(7,t46167),(8,t46168)])
theorem t23484_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,8,0,0,6,4] [] [] t23484 = true := by
  dsimp only [t23484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46164_ok,t46165_ok,t46166_ok,t46167_ok,t46168_ok]
  decide +kernel
def t23483 : CertTree := (.branch false t46159 [(2,t46160),(6,t46161),(7,t46162),(8,t46163)])
theorem t23483_ok : checkTreeNode 12 85 9 [1,2,0,7,5,8,0,0,0,6,4] [] [] t23483 = true := by
  dsimp only [t23483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46159_ok,t46160_ok,t46161_ok,t46162_ok,t46163_ok]
  decide +kernel
def t23482 : CertTree := (.conflictDup 1 3 9 11)
theorem t23482_ok : checkTreeNode 12 85 9 [1,2,8,7,5,0,0,0,0,6,4] [] [] t23482 = true := by
  decide +kernel
def t23481 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t23481_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,0,0,0,6,4] [8] [] t23481 = true := by
  decide +kernel
def t23342 : CertTree := (.branch false t45894 [(2,t45895),(4,t45896),(5,t45897),(6,t45898)])
theorem t23342_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,8,7,6,4] [] [] t23342 = true := by
  dsimp only [t23342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45894_ok,t45895_ok,t45896_ok,t45897_ok,t45898_ok]
  decide +kernel
def t23341 : CertTree := (.branch false t45889 [(2,t45890),(4,t45891),(5,t45892),(7,t45893)])
theorem t23341_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,8,0,7,6,4] [] [] t23341 = true := by
  dsimp only [t23341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45889_ok,t45890_ok,t45891_ok,t45892_ok,t45893_ok]
  decide +kernel
def t23340 : CertTree := (.branch false t45884 [(2,t45885),(4,t45886),(6,t45887),(7,t45888)])
theorem t23340_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,0,0,7,6,4] [] [] t23340 = true := by
  dsimp only [t23340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45884_ok,t45885_ok,t45886_ok,t45887_ok,t45888_ok]
  decide +kernel
def t23339 : CertTree := (.conflictDup 3 5 8 10)
theorem t23339_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,0,0,7,6,4] [] [] t23339 = true := by
  decide +kernel
def t23338 : CertTree := (.conflictDup 1 3 9 11)
theorem t23338_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,0,0,7,6,4] [] [] t23338 = true := by
  decide +kernel
def t23337 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t23337_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,0,7,6,4] [8] [] t23337 = true := by
  decide +kernel
def t23336 : CertTree := (.branch false t45879 [(2,t45880),(4,t45881),(5,t45882),(6,t45883)])
theorem t23336_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,7,8,6,4] [] [] t23336 = true := by
  dsimp only [t23336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45879_ok,t45880_ok,t45881_ok,t45882_ok,t45883_ok]
  decide +kernel
def t23335 : CertTree := (.branch false t45874 [(2,t45875),(4,t45876),(5,t45877),(8,t45878)])
theorem t23335_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,8,7,0,6,4] [] [] t23335 = true := by
  dsimp only [t23335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45874_ok,t45875_ok,t45876_ok,t45877_ok,t45878_ok]
  decide +kernel
def t23334 : CertTree := (.branch false t45869 [(2,t45870),(4,t45871),(6,t45872),(8,t45873)])
theorem t23334_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,0,7,0,6,4] [] [] t23334 = true := by
  dsimp only [t23334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45869_ok,t45870_ok,t45871_ok,t45872_ok,t45873_ok]
  decide +kernel
def t23333 : CertTree := (.branch false t45864 [(2,t45865),(5,t45866),(6,t45867),(8,t45868)])
theorem t23333_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,0,7,0,6,4] [] [] t23333 = true := by
  dsimp only [t23333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45864_ok,t45865_ok,t45866_ok,t45867_ok,t45868_ok]
  decide +kernel
def t23332 : CertTree := (.conflictDup 1 3 9 11)
theorem t23332_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,0,7,0,6,4] [] [] t23332 = true := by
  decide +kernel
def t23331 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t23331_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,0,7,0,6,4] [8] [] t23331 = true := by
  decide +kernel
def t11291 : CertTree := (.branch false t23487 [(2,t23488),(3,t23489),(6,t23490),(7,t23491),(8,t23492)])
theorem t11291_ok : checkTreeNode 12 85 8 [1,2,0,0,5,7,0,0,0,6,4] [] [] t11291 = true := by
  dsimp only [t11291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23487_ok,t23488_ok,t23489_ok,t23490_ok,t23491_ok,t23492_ok]
  decide +kernel
def t11290 : CertTree := (.branch false t23481 [(2,t23482),(5,t23483),(6,t23484),(7,t23485),(8,t23486)])
theorem t11290_ok : checkTreeNode 12 85 8 [1,2,0,7,5,0,0,0,0,6,4] [] [] t11290 = true := by
  dsimp only [t11290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23481_ok,t23482_ok,t23483_ok,t23484_ok,t23485_ok,t23486_ok]
  decide +kernel
def t11289 : CertTree := (.conflictDup 0 3 9 11)
theorem t11289_ok : checkTreeNode 12 85 8 [1,2,7,0,5,0,0,0,0,6,4] [] [] t11289 = true := by
  decide +kernel
def t11288 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t11288_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,0,0,6,4] [7] [] t11288 = true := by
  decide +kernel
def t11252 : CertTree := (.branch false t23337 [(2,t23338),(4,t23339),(5,t23340),(6,t23341),(7,t23342)])
theorem t11252_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,0,7,6,4] [] [] t11252 = true := by
  dsimp only [t11252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23337_ok,t23338_ok,t23339_ok,t23340_ok,t23341_ok,t23342_ok]
  decide +kernel
def t11251 : CertTree := (.branch false t23331 [(2,t23332),(4,t23333),(5,t23334),(6,t23335),(8,t23336)])
theorem t11251_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,0,7,0,6,4] [] [] t11251 = true := by
  dsimp only [t11251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23331_ok,t23332_ok,t23333_ok,t23334_ok,t23335_ok,t23336_ok]
  decide +kernel
end Pure12L85
