import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230235 : CertTree := (.conflictDup 2 5 6 9)
theorem t230235_ok : checkTreeNode 11 72 18 [3,10,1,17,7,5,4,15,6,2] [] [] t230235 = true := by
  decide +kernel
def t230234 : CertTree := (.dual 12 [(1,p 0x78e41852082902)] [])
theorem t230234_ok : checkTreeNode 11 72 18 [3,10,1,0,7,5,4,15,6,2] [17] [] t230234 = true := by
  decide +kernel
def t229608 : CertTree := (.branch false t230234 [(3,t230235)])
theorem t229608_ok : checkTreeNode 11 72 17 [3,10,1,0,7,5,4,15,6,2] [] [] t229608 = true := by
  dsimp only [t229608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230234_ok,t230235_ok]
  decide +kernel
def t228025 : CertTree := (.advance 4 7 t229608)
theorem t228025_ok : checkTreeNode 11 72 16 [3,10,1,0,7,5,4,15,6,2] [] [] t228025 = true := by
  dsimp only [t228025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229608_ok]
  decide +kernel
def t228024 : CertTree := (.conflictDup 2 4 4 7)
theorem t228024_ok : checkTreeNode 11 72 16 [3,10,1,15,7,5,4,0,6,2] [] [] t228024 = true := by
  decide +kernel
def t228023 : CertTree := (.dual 1 [(1,p 0x84202106)] [])
theorem t228023_ok : checkTreeNode 11 72 16 [3,10,1,0,7,5,4,0,6,2] [15] [] t228023 = true := by
  decide +kernel
def t228022 : CertTree := (.conflictDup 2 5 7 9)
theorem t228022_ok : checkTreeNode 11 72 16 [3,5,1,15,7,10,4,12,11,2] [] [] t228022 = true := by
  decide +kernel
def t228021 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228021_ok : checkTreeNode 11 72 16 [3,5,1,0,7,10,4,12,11,2] [15] [] t228021 = true := by
  decide +kernel
def t224921 : CertTree := (.branch false t228023 [(3,t228024),(7,t228025)])
theorem t224921_ok : checkTreeNode 11 72 15 [3,10,1,0,7,5,4,0,6,2] [] [] t224921 = true := by
  dsimp only [t224921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228023_ok,t228024_ok,t228025_ok]
  decide +kernel
def t224920 : CertTree := (.conflictDup 4 6 7 9)
theorem t224920_ok : checkTreeNode 11 72 15 [3,6,1,0,5,14,4,8,11,2] [] [] t224920 = true := by
  decide +kernel
def t224919 : CertTree := (.conflictDup 1 4 7 10)
theorem t224919_ok : checkTreeNode 11 72 15 [3,6,1,14,5,0,4,8,11,2] [] [] t224919 = true := by
  decide +kernel
def t224918 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t224918_ok : checkTreeNode 11 72 15 [3,6,1,0,5,0,4,8,11,2] [14] [] t224918 = true := by
  decide +kernel
def t224917 : CertTree := (.conflictDup 0 4 7 10)
theorem t224917_ok : checkTreeNode 11 72 15 [3,5,1,14,7,13,4,11,10,2] [] [] t224917 = true := by
  decide +kernel
def t224916 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224916_ok : checkTreeNode 11 72 15 [3,5,1,0,7,13,4,11,10,2] [14] [] t224916 = true := by
  decide +kernel
def t224915 : CertTree := (.conflictDup 0 4 7 9)
theorem t224915_ok : checkTreeNode 11 72 15 [3,5,1,14,7,11,4,13,10,2] [] [] t224915 = true := by
  decide +kernel
def t224914 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224914_ok : checkTreeNode 11 72 15 [3,5,1,0,7,11,4,13,10,2] [14] [] t224914 = true := by
  decide +kernel
def t224913 : CertTree := (.branch false t228021 [(3,t228022)])
theorem t224913_ok : checkTreeNode 11 72 15 [3,5,1,0,7,10,4,12,11,2] [] [] t224913 = true := by
  dsimp only [t224913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228021_ok,t228022_ok]
  decide +kernel
def t218023 : CertTree := (.conflictDup 4 6 7 10)
theorem t218023_ok : checkTreeNode 11 72 14 [3,7,1,0,6,13,4,5,12,2] [] [] t218023 = true := by
  decide +kernel
def t218022 : CertTree := (.conflictDup 2 4 8 10)
theorem t218022_ok : checkTreeNode 11 72 14 [3,7,1,13,6,0,4,5,12,2] [] [] t218022 = true := by
  decide +kernel
def t218021 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t218021_ok : checkTreeNode 11 72 14 [3,7,1,0,6,0,4,5,12,2] [13] [] t218021 = true := by
  decide +kernel
def t218020 : CertTree := (.conflictDup 4 6 7 9)
theorem t218020_ok : checkTreeNode 11 72 14 [3,7,1,0,6,12,4,5,13,2] [] [] t218020 = true := by
  decide +kernel
def t218019 : CertTree := (.conflictDup 1 4 5 8)
theorem t218019_ok : checkTreeNode 11 72 14 [3,7,1,13,6,12,4,5,0,2] [] [] t218019 = true := by
  decide +kernel
def t218018 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t218018_ok : checkTreeNode 11 72 14 [3,7,1,0,6,12,4,5,0,2] [13] [] t218018 = true := by
  decide +kernel
def t218017 : CertTree := (.advance 0 3 t224921)
theorem t218017_ok : checkTreeNode 11 72 14 [3,10,1,0,7,5,4,0,6,2] [] [] t218017 = true := by
  dsimp only [t218017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224921_ok]
  decide +kernel
def t218016 : CertTree := (.conflictDup 0 4 7 9)
theorem t218016_ok : checkTreeNode 11 72 14 [3,11,1,6,0,5,4,13,8,2] [] [] t218016 = true := by
  decide +kernel
def t218015 : CertTree := (.conflictDup 1 4 4 6)
theorem t218015_ok : checkTreeNode 11 72 14 [3,11,1,6,13,5,4,0,8,2] [] [] t218015 = true := by
  decide +kernel
def t218014 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218014_ok : checkTreeNode 11 72 14 [3,11,1,6,0,5,4,0,8,2] [13] [] t218014 = true := by
  decide +kernel
def t218013 : CertTree := (.branch false t224918 [(3,t224919),(5,t224920)])
theorem t218013_ok : checkTreeNode 11 72 14 [3,6,1,0,5,0,4,8,11,2] [] [] t218013 = true := by
  dsimp only [t218013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224918_ok,t224919_ok,t224920_ok]
  decide +kernel
def t218012 : CertTree := (.conflictDup 5 7 8 10)
theorem t218012_ok : checkTreeNode 11 72 14 [3,6,1,0,5,11,4,8,13,2] [] [] t218012 = true := by
  decide +kernel
def t218011 : CertTree := (.conflictDup 0 4 5 8)
theorem t218011_ok : checkTreeNode 11 72 14 [3,6,1,13,5,11,4,8,0,2] [] [] t218011 = true := by
  decide +kernel
def t218010 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t218010_ok : checkTreeNode 11 72 14 [3,6,1,0,5,11,4,8,0,2] [13] [] t218010 = true := by
  decide +kernel
def t218009 : CertTree := (.branch false t224916 [(3,t224917)])
theorem t218009_ok : checkTreeNode 11 72 14 [3,5,1,0,7,13,4,11,10,2] [] [] t218009 = true := by
  dsimp only [t218009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224916_ok,t224917_ok]
  decide +kernel
def t218008 : CertTree := (.conflictDup 2 5 7 9)
theorem t218008_ok : checkTreeNode 11 72 14 [3,5,1,13,7,0,4,11,10,2] [] [] t218008 = true := by
  decide +kernel
def t218007 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t218007_ok : checkTreeNode 11 72 14 [3,5,1,0,7,0,4,11,10,2] [13] [] t218007 = true := by
  decide +kernel
def t218006 : CertTree := (.branch false t224914 [(3,t224915)])
theorem t218006_ok : checkTreeNode 11 72 14 [3,5,1,0,7,11,4,13,10,2] [] [] t218006 = true := by
  dsimp only [t218006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224914_ok,t224915_ok]
  decide +kernel
def t218005 : CertTree := (.conflictDup 0 4 4 7)
theorem t218005_ok : checkTreeNode 11 72 14 [3,5,1,13,7,11,4,0,10,2] [] [] t218005 = true := by
  decide +kernel
def t218004 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t218004_ok : checkTreeNode 11 72 14 [3,5,1,0,7,11,4,0,10,2] [13] [] t218004 = true := by
  decide +kernel
def t218003 : CertTree := (.advance 5 7 t224913)
theorem t218003_ok : checkTreeNode 11 72 14 [3,5,1,0,7,10,4,12,11,2] [] [] t218003 = true := by
  dsimp only [t218003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224913_ok]
  decide +kernel
def t203659 : CertTree := (.branch false t218021 [(3,t218022),(5,t218023)])
theorem t203659_ok : checkTreeNode 11 72 13 [3,7,1,0,6,0,4,5,12,2] [] [] t203659 = true := by
  dsimp only [t203659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218021_ok,t218022_ok,t218023_ok]
  decide +kernel
def t203658 : CertTree := (.branch false t218018 [(3,t218019),(8,t218020)])
theorem t203658_ok : checkTreeNode 11 72 13 [3,7,1,0,6,12,4,5,0,2] [] [] t203658 = true := by
  dsimp only [t203658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218018_ok,t218019_ok,t218020_ok]
  decide +kernel
def t203657 : CertTree := (.dual 7 [(1,p 0x54a4a0524e4483143188)] [])
theorem t203657_ok : checkTreeNode 11 72 13 [3,7,1,12,6,0,4,5,0,2] [] [] t203657 = true := by
  decide +kernel
def t203656 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t203656_ok : checkTreeNode 11 72 13 [3,7,1,0,6,0,4,5,0,2] [12] [] t203656 = true := by
  decide +kernel
def t203655 : CertTree := (.advance 0 2 t218017)
theorem t203655_ok : checkTreeNode 11 72 13 [3,10,1,0,7,5,4,0,6,2] [] [] t203655 = true := by
  dsimp only [t203655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218017_ok]
  decide +kernel
def t203654 : CertTree := (.branch false t218014 [(4,t218015),(7,t218016)])
theorem t203654_ok : checkTreeNode 11 72 13 [3,11,1,6,0,5,4,0,8,2] [] [] t203654 = true := by
  dsimp only [t203654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218014_ok,t218015_ok,t218016_ok]
  decide +kernel
def t203653 : CertTree := (.advance 8 10 t218013)
theorem t203653_ok : checkTreeNode 11 72 13 [3,6,1,0,5,0,4,8,11,2] [] [] t203653 = true := by
  dsimp only [t203653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218013_ok]
  decide +kernel
def t203652 : CertTree := (.branch false t218010 [(3,t218011),(8,t218012)])
theorem t203652_ok : checkTreeNode 11 72 13 [3,6,1,0,5,11,4,8,0,2] [] [] t203652 = true := by
  dsimp only [t203652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218010_ok,t218011_ok,t218012_ok]
  decide +kernel
def t203651 : CertTree := (.branch false t218007 [(3,t218008),(5,t218009)])
theorem t203651_ok : checkTreeNode 11 72 13 [3,5,1,0,7,0,4,11,10,2] [] [] t203651 = true := by
  dsimp only [t203651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218007_ok,t218008_ok,t218009_ok]
  decide +kernel
def t203650 : CertTree := (.branch false t218004 [(3,t218005),(7,t218006)])
theorem t203650_ok : checkTreeNode 11 72 13 [3,5,1,0,7,11,4,0,10,2] [] [] t203650 = true := by
  dsimp only [t203650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218004_ok,t218005_ok,t218006_ok]
  decide +kernel
def t203649 : CertTree := (.conflictDup 4 7 7 10)
theorem t203649_ok : checkTreeNode 11 72 13 [3,5,1,0,7,12,4,10,11,2] [] [] t203649 = true := by
  decide +kernel
def t203648 : CertTree := (.conflictDup 2 4 8 10)
theorem t203648_ok : checkTreeNode 11 72 13 [3,5,1,12,7,0,4,10,11,2] [] [] t203648 = true := by
  decide +kernel
def t203647 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203647_ok : checkTreeNode 11 72 13 [3,5,1,0,7,0,4,10,11,2] [12] [] t203647 = true := by
  decide +kernel
def t203646 : CertTree := (.conflictDup 6 8 8 10)
theorem t203646_ok : checkTreeNode 11 72 13 [3,5,1,0,7,11,4,10,12,2] [] [] t203646 = true := by
  decide +kernel
def t203645 : CertTree := (.conflictDup 1 5 5 8)
theorem t203645_ok : checkTreeNode 11 72 13 [3,5,1,12,7,11,4,10,0,2] [] [] t203645 = true := by
  decide +kernel
def t203644 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203644_ok : checkTreeNode 11 72 13 [3,5,1,0,7,11,4,10,0,2] [12] [] t203644 = true := by
  decide +kernel
def t203643 : CertTree := (.advance 8 10 t218003)
theorem t203643_ok : checkTreeNode 11 72 13 [3,5,1,0,7,10,4,12,11,2] [] [] t203643 = true := by
  dsimp only [t203643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218003_ok]
  decide +kernel
def t203642 : CertTree := (.conflictDup 2 4 8 10)
theorem t203642_ok : checkTreeNode 11 72 13 [3,5,1,12,7,10,4,0,11,2] [] [] t203642 = true := by
  decide +kernel
def t203641 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t203641_ok : checkTreeNode 11 72 13 [3,5,1,0,7,10,4,0,11,2] [12] [] t203641 = true := by
  decide +kernel
def t203640 : CertTree := (.conflictDup 5 7 8 10)
theorem t203640_ok : checkTreeNode 11 72 13 [3,5,1,0,7,10,4,11,12,2] [] [] t203640 = true := by
  decide +kernel
def t203639 : CertTree := (.conflictDup 1 5 5 8)
theorem t203639_ok : checkTreeNode 11 72 13 [3,5,1,12,7,10,4,11,0,2] [] [] t203639 = true := by
  decide +kernel
def t203638 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203638_ok : checkTreeNode 11 72 13 [3,5,1,0,7,10,4,11,0,2] [12] [] t203638 = true := by
  decide +kernel
def t177715 : CertTree := (.branch false t203656 [(3,t203657),(5,t203658),(8,t203659)])
theorem t177715_ok : checkTreeNode 11 72 12 [3,7,1,0,6,0,4,5,0,2] [] [] t177715 = true := by
  dsimp only [t177715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203656_ok,t203657_ok,t203658_ok,t203659_ok]
  decide +kernel
def t177714 : CertTree := (.advance 4 6 t203655)
theorem t177714_ok : checkTreeNode 11 72 12 [3,10,1,0,7,5,4,0,6,2] [] [] t177714 = true := by
  dsimp only [t177714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203655_ok]
  decide +kernel
def t177713 : CertTree := (.dual 7 [(1,p 0x1e314818a3122082)] [])
theorem t177713_ok : checkTreeNode 11 72 12 [3,0,1,6,0,5,4,11,8,2] [] [] t177713 = true := by
  decide +kernel
def t177712 : CertTree := (.dual 10 [(1,p 0x54a41c520c21051a3082)] [])
theorem t177712_ok : checkTreeNode 11 72 12 [3,0,1,6,11,5,4,0,8,2] [] [] t177712 = true := by
  decide +kernel
def t177711 : CertTree := (.advance 1 3 t203654)
theorem t177711_ok : checkTreeNode 11 72 12 [3,11,1,6,0,5,4,0,8,2] [] [] t177711 = true := by
  dsimp only [t177711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203654_ok]
  decide +kernel
def t177710 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177710_ok : checkTreeNode 11 72 12 [3,0,1,6,0,5,4,0,8,2] [11] [] t177710 = true := by
  decide +kernel
def t177709 : CertTree := (.advance 6 8 t203653)
theorem t177709_ok : checkTreeNode 11 72 12 [3,6,1,0,5,0,4,8,11,2] [] [] t177709 = true := by
  dsimp only [t177709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203653_ok]
  decide +kernel
def t177708 : CertTree := (.advance 6 8 t203652)
theorem t177708_ok : checkTreeNode 11 72 12 [3,6,1,0,5,11,4,8,0,2] [] [] t177708 = true := by
  dsimp only [t177708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203652_ok]
  decide +kernel
def t177707 : CertTree := (.conflictDup 2 4 6 8)
theorem t177707_ok : checkTreeNode 11 72 12 [3,6,1,11,5,0,4,8,0,2] [] [] t177707 = true := by
  decide +kernel
def t177706 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177706_ok : checkTreeNode 11 72 12 [3,6,1,0,5,0,4,8,0,2] [11] [] t177706 = true := by
  decide +kernel
def t177705 : CertTree := (.advance 8 10 t203651)
theorem t177705_ok : checkTreeNode 11 72 12 [3,5,1,0,7,0,4,11,10,2] [] [] t177705 = true := by
  dsimp only [t177705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203651_ok]
  decide +kernel
def t177704 : CertTree := (.advance 8 10 t203650)
theorem t177704_ok : checkTreeNode 11 72 12 [3,5,1,0,7,11,4,0,10,2] [] [] t177704 = true := by
  dsimp only [t177704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203650_ok]
  decide +kernel
def t177703 : CertTree := (.conflictDup 2 4 8 10)
theorem t177703_ok : checkTreeNode 11 72 12 [3,5,1,11,7,0,4,0,10,2] [] [] t177703 = true := by
  decide +kernel
def t177702 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t177702_ok : checkTreeNode 11 72 12 [3,5,1,0,7,0,4,0,10,2] [11] [] t177702 = true := by
  decide +kernel
def t177701 : CertTree := (.branch false t203647 [(3,t203648),(5,t203649)])
theorem t177701_ok : checkTreeNode 11 72 12 [3,5,1,0,7,0,4,10,11,2] [] [] t177701 = true := by
  dsimp only [t177701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203647_ok,t203648_ok,t203649_ok]
  decide +kernel
def t177700 : CertTree := (.branch false t203644 [(3,t203645),(8,t203646)])
theorem t177700_ok : checkTreeNode 11 72 12 [3,5,1,0,7,11,4,10,0,2] [] [] t177700 = true := by
  dsimp only [t177700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203644_ok,t203645_ok,t203646_ok]
  decide +kernel
def t177699 : CertTree := (.dual 10000 [(1429,p 0x1529281e398a),(1428,p 0x1525281e318a)] [])
theorem t177699_ok : checkTreeNode 11 72 12 [3,5,1,11,7,0,4,10,0,2] [] [] t177699 = true := by
  decide +kernel
def t177698 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177698_ok : checkTreeNode 11 72 12 [3,5,1,0,7,0,4,10,0,2] [11] [] t177698 = true := by
  decide +kernel
def t177697 : CertTree := (.branch false t203641 [(3,t203642),(7,t203643)])
theorem t177697_ok : checkTreeNode 11 72 12 [3,5,1,0,7,10,4,0,11,2] [] [] t177697 = true := by
  dsimp only [t177697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203641_ok,t203642_ok,t203643_ok]
  decide +kernel
def t177696 : CertTree := (.branch false t203638 [(3,t203639),(8,t203640)])
theorem t177696_ok : checkTreeNode 11 72 12 [3,5,1,0,7,10,4,11,0,2] [] [] t177696 = true := by
  dsimp only [t177696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203638_ok,t203639_ok,t203640_ok]
  decide +kernel
def t177695 : CertTree := (.conflictDup 1 4 4 6)
theorem t177695_ok : checkTreeNode 11 72 12 [3,5,1,11,7,10,4,0,0,2] [] [] t177695 = true := by
  decide +kernel
def t177694 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t177694_ok : checkTreeNode 11 72 12 [3,5,1,0,7,10,4,0,0,2] [11] [] t177694 = true := by
  decide +kernel
def t143586 : CertTree := (.advance 0 3 t177715)
theorem t143586_ok : checkTreeNode 11 72 11 [3,7,1,0,6,0,4,5,0,2] [] [] t143586 = true := by
  dsimp only [t143586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177715_ok]
  decide +kernel
def t143585 : CertTree := (.conflictDup 4 7 7 9)
theorem t143585_ok : checkTreeNode 11 72 11 [3,0,1,0,7,5,4,10,6,2] [] [] t143585 = true := by
  decide +kernel
def t143584 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t143584_ok : checkTreeNode 11 72 11 [3,0,1,10,7,5,4,0,6,2] [] [] t143584 = true := by
  decide +kernel
def t143583 : CertTree := (.advance 1 3 t177714)
theorem t143583_ok : checkTreeNode 11 72 11 [3,10,1,0,7,5,4,0,6,2] [] [] t143583 = true := by
  dsimp only [t143583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177714_ok]
  decide +kernel
def t143582 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143582_ok : checkTreeNode 11 72 11 [3,0,1,0,7,5,4,0,6,2] [10] [] t143582 = true := by
  decide +kernel
def t143581 : CertTree := (.branch false t177710 [(1,t177711),(4,t177712),(7,t177713)])
theorem t143581_ok : checkTreeNode 11 72 11 [3,0,1,6,0,5,4,0,8,2] [] [] t143581 = true := by
  dsimp only [t143581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177710_ok,t177711_ok,t177712_ok,t177713_ok]
  decide +kernel
def t143580 : CertTree := (.branch false t177706 [(3,t177707),(5,t177708),(8,t177709)])
theorem t143580_ok : checkTreeNode 11 72 11 [3,6,1,0,5,0,4,8,0,2] [] [] t143580 = true := by
  dsimp only [t143580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177706_ok,t177707_ok,t177708_ok,t177709_ok]
  decide +kernel
def t143579 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t143579_ok : checkTreeNode 11 72 11 [3,0,1,5,0,8,4,10,7,2] [] [] t143579 = true := by
  decide +kernel
def t143578 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t143578_ok : checkTreeNode 11 72 11 [3,0,1,5,10,8,4,0,7,2] [] [] t143578 = true := by
  decide +kernel
def t143577 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t143577_ok : checkTreeNode 11 72 11 [3,10,1,5,0,8,4,0,7,2] [] [] t143577 = true := by
  decide +kernel
def t143576 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143576_ok : checkTreeNode 11 72 11 [3,0,1,5,0,8,4,0,7,2] [10] [] t143576 = true := by
  decide +kernel
def t143575 : CertTree := (.branch false t177702 [(3,t177703),(5,t177704),(7,t177705)])
theorem t143575_ok : checkTreeNode 11 72 11 [3,5,1,0,7,0,4,0,10,2] [] [] t143575 = true := by
  dsimp only [t143575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177702_ok,t177703_ok,t177704_ok,t177705_ok]
  decide +kernel
def t143574 : CertTree := (.branch false t177698 [(3,t177699),(5,t177700),(8,t177701)])
theorem t143574_ok : checkTreeNode 11 72 11 [3,5,1,0,7,0,4,10,0,2] [] [] t143574 = true := by
  dsimp only [t143574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177698_ok,t177699_ok,t177700_ok,t177701_ok]
  decide +kernel
def t143573 : CertTree := (.branch false t177694 [(3,t177695),(7,t177696),(8,t177697)])
theorem t143573_ok : checkTreeNode 11 72 11 [3,5,1,0,7,10,4,0,0,2] [] [] t143573 = true := by
  dsimp only [t143573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177694_ok,t177695_ok,t177696_ok,t177697_ok]
  decide +kernel
def t143572 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t143572_ok : checkTreeNode 11 72 11 [3,5,1,10,7,0,4,0,0,2] [] [] t143572 = true := by
  decide +kernel
def t143571 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t143571_ok : checkTreeNode 11 72 11 [3,5,1,0,7,0,4,0,0,2] [10] [] t143571 = true := by
  decide +kernel
def t104201 : CertTree := (.advance 0 2 t143586)
theorem t104201_ok : checkTreeNode 11 72 10 [3,7,1,0,6,0,4,5,0,2] [] [] t104201 = true := by
  dsimp only [t104201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143586_ok]
  decide +kernel
def t104200 : CertTree := (.branch false t143582 [(1,t143583),(3,t143584),(7,t143585)])
theorem t104200_ok : checkTreeNode 11 72 10 [3,0,1,0,7,5,4,0,6,2] [] [] t104200 = true := by
  dsimp only [t104200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143582_ok,t143583_ok,t143584_ok,t143585_ok]
  decide +kernel
def t104199 : CertTree := (.advance 8 10 t143581)
theorem t104199_ok : checkTreeNode 11 72 10 [3,0,1,6,0,5,4,0,8,2] [] [] t104199 = true := by
  dsimp only [t104199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143581_ok]
  decide +kernel
def t104198 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t104198_ok : checkTreeNode 11 72 10 [3,0,1,0,5,7,4,9,6,2] [] [] t104198 = true := by
  decide +kernel
def t104197 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104197_ok : checkTreeNode 11 72 10 [3,0,1,9,5,7,4,0,6,2] [] [] t104197 = true := by
  decide +kernel
def t104196 : CertTree := (.conflictDup 0 2 4 6)
theorem t104196_ok : checkTreeNode 11 72 10 [3,9,1,0,5,7,4,0,6,2] [] [] t104196 = true := by
  decide +kernel
def t104195 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104195_ok : checkTreeNode 11 72 10 [3,0,1,0,5,7,4,0,6,2] [9] [] t104195 = true := by
  decide +kernel
def t104194 : CertTree := (.advance 0 3 t143580)
theorem t104194_ok : checkTreeNode 11 72 10 [3,6,1,0,5,0,4,8,0,2] [] [] t104194 = true := by
  dsimp only [t104194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143580_ok]
  decide +kernel
def t104193 : CertTree := (.branch false t143576 [(1,t143577),(4,t143578),(7,t143579)])
theorem t104193_ok : checkTreeNode 11 72 10 [3,0,1,5,0,8,4,0,7,2] [] [] t104193 = true := by
  dsimp only [t104193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143576_ok,t143577_ok,t143578_ok,t143579_ok]
  decide +kernel
def t104192 : CertTree := (.dual 10002 [(1667,p 0x1a314818a3122082)] [])
theorem t104192_ok : checkTreeNode 11 72 10 [3,0,1,5,0,7,4,9,8,2] [] [] t104192 = true := by
  decide +kernel
def t104191 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104191_ok : checkTreeNode 11 72 10 [3,0,1,5,9,7,4,0,8,2] [] [] t104191 = true := by
  decide +kernel
def t104190 : CertTree := (.conflictDup 1 3 8 10)
theorem t104190_ok : checkTreeNode 11 72 10 [3,9,1,5,0,7,4,0,8,2] [] [] t104190 = true := by
  decide +kernel
def t104189 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t104189_ok : checkTreeNode 11 72 10 [3,0,1,5,0,7,4,0,8,2] [9] [] t104189 = true := by
  decide +kernel
def t104188 : CertTree := (.branch false t143571 [(3,t143572),(5,t143573),(7,t143574),(8,t143575)])
theorem t104188_ok : checkTreeNode 11 72 10 [3,5,1,0,7,0,4,0,0,2] [] [] t104188 = true := by
  dsimp only [t104188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143571_ok,t143572_ok,t143573_ok,t143574_ok,t143575_ok]
  decide +kernel
def t65192 : CertTree := (.advance 6 8 t104201)
theorem t65192_ok : checkTreeNode 11 72 9 [3,7,1,0,6,0,4,5,0,2] [] [] t65192 = true := by
  dsimp only [t65192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104201_ok]
  decide +kernel
def t65191 : CertTree := (.advance 5 7 t104200)
theorem t65191_ok : checkTreeNode 11 72 9 [3,0,1,0,7,5,4,0,6,2] [] [] t65191 = true := by
  dsimp only [t65191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104200_ok]
  decide +kernel
def t65190 : CertTree := (.advance 5 7 t104199)
theorem t65190_ok : checkTreeNode 11 72 9 [3,0,1,6,0,5,4,0,8,2] [] [] t65190 = true := by
  dsimp only [t65190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104199_ok]
  decide +kernel
def t65189 : CertTree := (.dual 10003 [(102,p 0x54a4a0524e292622394818a3162882),(1225,p 0x54a4a0524e25261e314818a3122082),(306,p 0x525214a5122082)] [])
theorem t65189_ok : checkTreeNode 11 72 9 [3,0,1,6,0,5,4,8,0,2] [] [] t65189 = true := by
  decide +kernel
def t65188 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t65188_ok : checkTreeNode 11 72 9 [3,0,1,6,8,5,4,0,0,2] [] [] t65188 = true := by
  decide +kernel
def t65187 : CertTree := (.conflictDup 1 3 5 7)
theorem t65187_ok : checkTreeNode 11 72 9 [3,8,1,6,0,5,4,0,0,2] [] [] t65187 = true := by
  decide +kernel
def t65186 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t65186_ok : checkTreeNode 11 72 9 [3,0,1,6,0,5,4,0,0,2] [8] [] t65186 = true := by
  decide +kernel
def t65185 : CertTree := (.branch false t104195 [(1,t104196),(3,t104197),(7,t104198)])
theorem t65185_ok : checkTreeNode 11 72 9 [3,0,1,0,5,7,4,0,6,2] [] [] t65185 = true := by
  dsimp only [t65185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104195_ok,t104196_ok,t104197_ok,t104198_ok]
  decide +kernel
def t65184 : CertTree := (.conflictDup 4 7 7 9)
theorem t65184_ok : checkTreeNode 11 72 9 [3,0,1,0,5,6,4,8,7,2] [] [] t65184 = true := by
  decide +kernel
def t65183 : CertTree := (.conflictDup 2 4 8 10)
theorem t65183_ok : checkTreeNode 11 72 9 [3,0,1,8,5,6,4,0,7,2] [] [] t65183 = true := by
  decide +kernel
def t65182 : CertTree := (.conflictDup 1 3 8 10)
theorem t65182_ok : checkTreeNode 11 72 9 [3,8,1,0,5,6,4,0,7,2] [] [] t65182 = true := by
  decide +kernel
def t65181 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t65181_ok : checkTreeNode 11 72 9 [3,0,1,0,5,6,4,0,7,2] [8] [] t65181 = true := by
  decide +kernel
def t65180 : CertTree := (.conflictDup 0 3 8 10)
theorem t65180_ok : checkTreeNode 11 72 9 [3,6,1,0,5,0,4,0,8,2] [] [] t65180 = true := by
  decide +kernel
def t65179 : CertTree := (.advance 0 2 t104194)
theorem t65179_ok : checkTreeNode 11 72 9 [3,6,1,0,5,0,4,8,0,2] [] [] t65179 = true := by
  dsimp only [t65179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104194_ok]
  decide +kernel
def t65178 : CertTree := (.dual 2 [(1,p 0x5512107122106)] [])
theorem t65178_ok : checkTreeNode 11 72 9 [3,6,1,0,5,8,4,0,0,2] [] [] t65178 = true := by
  decide +kernel
def t65177 : CertTree := (.conflictDup 0 2 2 4)
theorem t65177_ok : checkTreeNode 11 72 9 [3,6,1,8,5,0,4,0,0,2] [] [] t65177 = true := by
  decide +kernel
def t65176 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65176_ok : checkTreeNode 11 72 9 [3,6,1,0,5,0,4,0,0,2] [8] [] t65176 = true := by
  decide +kernel
def t65175 : CertTree := (.dual 10002 [(1111,p 0x89e314818a3122082),(556,p 0x89a294814a3122082)] [])
theorem t65175_ok : checkTreeNode 11 72 9 [3,0,1,5,0,0,4,8,7,2] [] [] t65175 = true := by
  decide +kernel
def t65174 : CertTree := (.advance 8 10 t104193)
theorem t65174_ok : checkTreeNode 11 72 9 [3,0,1,5,0,8,4,0,7,2] [] [] t65174 = true := by
  dsimp only [t65174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104193_ok]
  decide +kernel
def t65173 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t65173_ok : checkTreeNode 11 72 9 [3,0,1,5,8,0,4,0,7,2] [] [] t65173 = true := by
  decide +kernel
def t65172 : CertTree := (.conflictDup 1 3 8 10)
theorem t65172_ok : checkTreeNode 11 72 9 [3,8,1,5,0,0,4,0,7,2] [] [] t65172 = true := by
  decide +kernel
def t65171 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t65171_ok : checkTreeNode 11 72 9 [3,0,1,5,0,0,4,0,7,2] [8] [] t65171 = true := by
  decide +kernel
def t65170 : CertTree := (.branch false t104189 [(1,t104190),(4,t104191),(7,t104192)])
theorem t65170_ok : checkTreeNode 11 72 9 [3,0,1,5,0,7,4,0,8,2] [] [] t65170 = true := by
  dsimp only [t65170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104189_ok,t104190_ok,t104191_ok,t104192_ok]
  decide +kernel
def t65169 : CertTree := (.dual 10002 [(1111,p 0x2a525029271e314818a3122082),(556,p 0x2a525029271a294814a3122082)] [])
theorem t65169_ok : checkTreeNode 11 72 9 [3,0,1,5,0,7,4,8,0,2] [] [] t65169 = true := by
  decide +kernel
def t65168 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t65168_ok : checkTreeNode 11 72 9 [3,0,1,5,8,7,4,0,0,2] [] [] t65168 = true := by
  decide +kernel
def t65167 : CertTree := (.conflictDup 0 2 5 7)
theorem t65167_ok : checkTreeNode 11 72 9 [3,8,1,5,0,7,4,0,0,2] [] [] t65167 = true := by
  decide +kernel
def t65166 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t65166_ok : checkTreeNode 11 72 9 [3,0,1,5,0,7,4,0,0,2] [8] [] t65166 = true := by
  decide +kernel
def t65165 : CertTree := (.advance 0 3 t104188)
theorem t65165_ok : checkTreeNode 11 72 9 [3,5,1,0,7,0,4,0,0,2] [] [] t65165 = true := by
  dsimp only [t65165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104188_ok]
  decide +kernel
def t34233 : CertTree := (.conflictDup 6 8 8 10)
theorem t34233_ok : checkTreeNode 11 72 8 [3,0,1,0,0,6,4,5,7,2] [] [] t34233 = true := by
  decide +kernel
def t34232 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t34232_ok : checkTreeNode 11 72 8 [3,0,1,0,7,6,4,5,0,2] [] [] t34232 = true := by
  decide +kernel
def t34231 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e292622314818a3122082),(500,p 0x54a4a0524e252622314818a3122082),(334,p 0x54a4a0524e25261e314818a3122082),(500,p 0x2a4a5018a5122082)] [])
theorem t34231_ok : checkTreeNode 11 72 8 [3,0,1,7,0,6,4,5,0,2] [] [] t34231 = true := by
  decide +kernel
def t34230 : CertTree := (.conflictDup 0 2 5 7)
theorem t34230_ok : checkTreeNode 11 72 8 [3,7,1,0,0,6,4,5,0,2] [] [] t34230 = true := by
  decide +kernel
def t34229 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t34229_ok : checkTreeNode 11 72 8 [3,0,1,0,0,6,4,5,0,2] [7] [] t34229 = true := by
  decide +kernel
def t34228 : CertTree := (.conflictDup 6 8 8 10)
theorem t34228_ok : checkTreeNode 11 72 8 [3,0,1,0,6,0,4,5,7,2] [] [] t34228 = true := by
  decide +kernel
def t34227 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t34227_ok : checkTreeNode 11 72 8 [3,0,1,0,6,7,4,5,0,2] [] [] t34227 = true := by
  decide +kernel
def t34226 : CertTree := (.dual 6 [(1,p 0x2a5250292722398a18c4122082)] [])
theorem t34226_ok : checkTreeNode 11 72 8 [3,0,1,7,6,0,4,5,0,2] [] [] t34226 = true := by
  decide +kernel
def t34225 : CertTree := (.advance 1 3 t65192)
theorem t34225_ok : checkTreeNode 11 72 8 [3,7,1,0,6,0,4,5,0,2] [] [] t34225 = true := by
  dsimp only [t34225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65192_ok]
  decide +kernel
def t34224 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t34224_ok : checkTreeNode 11 72 8 [3,0,1,0,6,0,4,5,0,2] [7] [] t34224 = true := by
  decide +kernel
def t34223 : CertTree := (.dual 9 [(1,p 0x3cb1483121882),(1,p 0x34b14830e1882)] [])
theorem t34223_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,4,7,6,2] [] [] t34223 = true := by
  decide +kernel
def t34222 : CertTree := (.advance 8 10 t65191)
theorem t34222_ok : checkTreeNode 11 72 8 [3,0,1,0,7,5,4,0,6,2] [] [] t34222 = true := by
  dsimp only [t34222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65191_ok]
  decide +kernel
def t34221 : CertTree := (.conflictDup 2 4 8 10)
theorem t34221_ok : checkTreeNode 11 72 8 [3,0,1,7,0,5,4,0,6,2] [] [] t34221 = true := by
  decide +kernel
def t34220 : CertTree := (.conflictDup 1 3 8 10)
theorem t34220_ok : checkTreeNode 11 72 8 [3,7,1,0,0,5,4,0,6,2] [] [] t34220 = true := by
  decide +kernel
def t34219 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t34219_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,4,0,6,2] [7] [] t34219 = true := by
  decide +kernel
def t34218 : CertTree := (.conflictDup 5 7 8 10)
theorem t34218_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,4,6,7,2] [] [] t34218 = true := by
  decide +kernel
def t34217 : CertTree := (.dual 10006 [(455,p 0x54a4a0524e292614929120831a3082),(1363,p 0xa94940910830e1882)] [])
theorem t34217_ok : checkTreeNode 11 72 8 [3,0,1,0,7,5,4,6,0,2] [] [] t34217 = true := by
  decide +kernel
def t34216 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e292622314818a3122082),(500,p 0x54a4a0524e252622314818a3122082),(334,p 0x54a4a0524e25261e314818a3122082),(500,p 0x2a4a5018a5122082)] [])
theorem t34216_ok : checkTreeNode 11 72 8 [3,0,1,7,0,5,4,6,0,2] [] [] t34216 = true := by
  decide +kernel
def t34215 : CertTree := (.conflictDup 0 2 6 8)
theorem t34215_ok : checkTreeNode 11 72 8 [3,7,1,0,0,5,4,6,0,2] [] [] t34215 = true := by
  decide +kernel
def t34214 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t34214_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,4,6,0,2] [7] [] t34214 = true := by
  decide +kernel
def t34213 : CertTree := (.conflictDup 5 7 8 10)
theorem t34213_ok : checkTreeNode 11 72 8 [3,0,1,0,6,5,4,0,7,2] [] [] t34213 = true := by
  decide +kernel
def t34212 : CertTree := (.conflictDup 4 6 6 8)
theorem t34212_ok : checkTreeNode 11 72 8 [3,0,1,0,6,5,4,7,0,2] [] [] t34212 = true := by
  decide +kernel
def t34211 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t34211_ok : checkTreeNode 11 72 8 [3,0,1,7,6,5,4,0,0,2] [] [] t34211 = true := by
  decide +kernel
def t34210 : CertTree := (.conflictDup 0 3 4 6)
theorem t34210_ok : checkTreeNode 11 72 8 [3,7,1,0,6,5,4,0,0,2] [] [] t34210 = true := by
  decide +kernel
def t34209 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t34209_ok : checkTreeNode 11 72 8 [3,0,1,0,6,5,4,0,0,2] [7] [] t34209 = true := by
  decide +kernel
def t34208 : CertTree := (.branch false t65186 [(1,t65187),(4,t65188),(7,t65189),(8,t65190)])
theorem t34208_ok : checkTreeNode 11 72 8 [3,0,1,6,0,5,4,0,0,2] [] [] t34208 = true := by
  dsimp only [t34208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65186_ok,t65187_ok,t65188_ok,t65189_ok,t65190_ok]
  decide +kernel
def t34207 : CertTree := (.dual 9 [(1,p 0x98e628b1483121882),(1,p 0x78c628b14830e1882)] [])
theorem t34207_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,4,7,6,2] [] [] t34207 = true := by
  decide +kernel
def t34206 : CertTree := (.advance 8 10 t65185)
theorem t34206_ok : checkTreeNode 11 72 8 [3,0,1,0,5,7,4,0,6,2] [] [] t34206 = true := by
  dsimp only [t34206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65185_ok]
  decide +kernel
def t34205 : CertTree := (.conflictDup 2 4 8 10)
theorem t34205_ok : checkTreeNode 11 72 8 [3,0,1,7,5,0,4,0,6,2] [] [] t34205 = true := by
  decide +kernel
def t34204 : CertTree := (.conflictDup 1 3 8 10)
theorem t34204_ok : checkTreeNode 11 72 8 [3,7,1,0,5,0,4,0,6,2] [] [] t34204 = true := by
  decide +kernel
def t34203 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t34203_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,4,0,6,2] [7] [] t34203 = true := by
  decide +kernel
def t34202 : CertTree := (.dual 9 [(1,p 0x98e628b1483121882),(1,p 0x78c628b14830e1882)] [])
theorem t34202_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,4,6,7,2] [] [] t34202 = true := by
  decide +kernel
def t34201 : CertTree := (.dual 10000 [(357,p 0x54a4a0524e292614929120831a3082),(1072,p 0x15292812938b14830e1882),(535,p 0x29290e1882)] [])
theorem t34201_ok : checkTreeNode 11 72 8 [3,0,1,0,5,7,4,6,0,2] [] [] t34201 = true := by
  decide +kernel
def t34200 : CertTree := (.dual 6 [(1,p 0x2a5250292722398a18c4122082)] [])
theorem t34200_ok : checkTreeNode 11 72 8 [3,0,1,7,5,0,4,6,0,2] [] [] t34200 = true := by
  decide +kernel
def t34199 : CertTree := (.conflictDup 0 2 6 8)
theorem t34199_ok : checkTreeNode 11 72 8 [3,7,1,0,5,0,4,6,0,2] [] [] t34199 = true := by
  decide +kernel
def t34198 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t34198_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,4,6,0,2] [7] [] t34198 = true := by
  decide +kernel
def t34197 : CertTree := (.branch false t65181 [(1,t65182),(3,t65183),(7,t65184)])
theorem t34197_ok : checkTreeNode 11 72 8 [3,0,1,0,5,6,4,0,7,2] [] [] t34197 = true := by
  dsimp only [t34197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65181_ok,t65182_ok,t65183_ok,t65184_ok]
  decide +kernel
def t34196 : CertTree := (.conflictDup 4 6 6 8)
theorem t34196_ok : checkTreeNode 11 72 8 [3,0,1,0,5,6,4,7,0,2] [] [] t34196 = true := by
  decide +kernel
def t34195 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t34195_ok : checkTreeNode 11 72 8 [3,0,1,7,5,6,4,0,0,2] [] [] t34195 = true := by
  decide +kernel
def t34194 : CertTree := (.conflictDup 0 2 5 7)
theorem t34194_ok : checkTreeNode 11 72 8 [3,7,1,0,5,6,4,0,0,2] [] [] t34194 = true := by
  decide +kernel
def t34193 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t34193_ok : checkTreeNode 11 72 8 [3,0,1,0,5,6,4,0,0,2] [7] [] t34193 = true := by
  decide +kernel
def t34192 : CertTree := (.branch false t65176 [(3,t65177),(5,t65178),(7,t65179),(8,t65180)])
theorem t34192_ok : checkTreeNode 11 72 8 [3,6,1,0,5,0,4,0,0,2] [] [] t34192 = true := by
  dsimp only [t34192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65176_ok,t65177_ok,t65178_ok,t65179_ok,t65180_ok]
  decide +kernel
def t34191 : CertTree := (.branch false t65171 [(1,t65172),(4,t65173),(5,t65174),(7,t65175)])
theorem t34191_ok : checkTreeNode 11 72 8 [3,0,1,5,0,0,4,0,7,2] [] [] t34191 = true := by
  dsimp only [t34191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65171_ok,t65172_ok,t65173_ok,t65174_ok,t65175_ok]
  decide +kernel
def t34190 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t34190_ok : checkTreeNode 11 72 8 [3,0,1,5,0,0,4,7,0,2] [] [] t34190 = true := by
  decide +kernel
def t34189 : CertTree := (.branch false t65166 [(1,t65167),(4,t65168),(7,t65169),(8,t65170)])
theorem t34189_ok : checkTreeNode 11 72 8 [3,0,1,5,0,7,4,0,0,2] [] [] t34189 = true := by
  dsimp only [t34189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65166_ok,t65167_ok,t65168_ok,t65169_ok,t65170_ok]
  decide +kernel
def t34188 : CertTree := (.dual 10003 [(1064,p 0xaaa520e44731439881cc3162882),(213,p 0xaaa520e1cc6162082)] [])
theorem t34188_ok : checkTreeNode 11 72 8 [3,0,1,5,7,0,4,0,0,2] [] [] t34188 = true := by
  decide +kernel
def t34187 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t34187_ok : checkTreeNode 11 72 8 [3,7,1,5,0,0,4,0,0,2] [] [] t34187 = true := by
  decide +kernel
def t34186 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t34186_ok : checkTreeNode 11 72 8 [3,0,1,5,0,0,4,0,0,2] [7] [] t34186 = true := by
  decide +kernel
def t34185 : CertTree := (.conflictDup 0 3 8 10)
theorem t34185_ok : checkTreeNode 11 72 8 [3,5,1,0,0,0,4,0,7,2] [] [] t34185 = true := by
  decide +kernel
def t34184 : CertTree := (.dual 2 [(1,p 0x29291e5922106),(1,p 0x294a)] [])
theorem t34184_ok : checkTreeNode 11 72 8 [3,5,1,0,0,0,4,7,0,2] [] [] t34184 = true := by
  decide +kernel
def t34183 : CertTree := (.dual 2 [(1,p 0x1544841c6922106)] [])
theorem t34183_ok : checkTreeNode 11 72 8 [3,5,1,0,0,7,4,0,0,2] [] [] t34183 = true := by
  decide +kernel
def t34182 : CertTree := (.advance 0 2 t65165)
theorem t34182_ok : checkTreeNode 11 72 8 [3,5,1,0,7,0,4,0,0,2] [] [] t34182 = true := by
  dsimp only [t34182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65165_ok]
  decide +kernel
def t34181 : CertTree := (.conflictDup 0 2 2 4)
theorem t34181_ok : checkTreeNode 11 72 8 [3,5,1,7,0,0,4,0,0,2] [] [] t34181 = true := by
  decide +kernel
def t34180 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t34180_ok : checkTreeNode 11 72 8 [3,5,1,0,0,0,4,0,0,2] [7] [] t34180 = true := by
  decide +kernel
def t15157 : CertTree := (.dual 10001 [(102,p 0x153cb1483122082),(408,p 0x113cb1483122082),(1225,p 0x113cb14830e1882),(102,p 0x112cb14830e1882),(306,p 0xf2cb14830e1882),(102,p 0xf2c910830e1882)] [])
theorem t15157_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,4,5,6,2] [] [] t15157 = true := by
  decide +kernel
def t15156 : CertTree := (.branch false t34229 [(1,t34230),(3,t34231),(4,t34232),(8,t34233)])
theorem t15156_ok : checkTreeNode 11 72 7 [3,0,1,0,0,6,4,5,0,2] [] [] t15156 = true := by
  dsimp only [t15156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34229_ok,t34230_ok,t34231_ok,t34232_ok,t34233_ok]
  decide +kernel
def t15155 : CertTree := (.branch false t34224 [(1,t34225),(3,t34226),(5,t34227),(8,t34228)])
theorem t15155_ok : checkTreeNode 11 72 7 [3,0,1,0,6,0,4,5,0,2] [] [] t15155 = true := by
  dsimp only [t15155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34224_ok,t34225_ok,t34226_ok,t34227_ok,t34228_ok]
  decide +kernel
def t15154 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t15154_ok : checkTreeNode 11 72 7 [3,0,1,6,0,0,4,5,0,2] [] [] t15154 = true := by
  decide +kernel
def t15153 : CertTree := (.conflictDup 0 2 6 8)
theorem t15153_ok : checkTreeNode 11 72 7 [3,6,1,0,0,0,4,5,0,2] [] [] t15153 = true := by
  decide +kernel
def t15152 : CertTree := (.dual 30 [(1,p 0x15292814939544f1883162882),(2,p 0x1529281493913cd1483122082),(2,p 0x2a52503cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t15152_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,4,5,0,2] [6] [] t15152 = true := by
  decide +kernel
def t15151 : CertTree := (.branch false t34219 [(1,t34220),(3,t34221),(4,t34222),(7,t34223)])
theorem t15151_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,4,0,6,2] [] [] t15151 = true := by
  dsimp only [t15151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34219_ok,t34220_ok,t34221_ok,t34222_ok,t34223_ok]
  decide +kernel
def t15150 : CertTree := (.branch false t34214 [(1,t34215),(3,t34216),(4,t34217),(8,t34218)])
theorem t15150_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,4,6,0,2] [] [] t15150 = true := by
  dsimp only [t15150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34214_ok,t34215_ok,t34216_ok,t34217_ok,t34218_ok]
  decide +kernel
def t15149 : CertTree := (.branch false t34209 [(1,t34210),(3,t34211),(7,t34212),(8,t34213)])
theorem t15149_ok : checkTreeNode 11 72 7 [3,0,1,0,6,5,4,0,0,2] [] [] t15149 = true := by
  dsimp only [t15149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34209_ok,t34210_ok,t34211_ok,t34212_ok,t34213_ok]
  decide +kernel
def t15148 : CertTree := (.advance 2 4 t34208)
theorem t15148_ok : checkTreeNode 11 72 7 [3,0,1,6,0,5,4,0,0,2] [] [] t15148 = true := by
  dsimp only [t15148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34208_ok]
  decide +kernel
def t15147 : CertTree := (.conflictDup 0 2 5 7)
theorem t15147_ok : checkTreeNode 11 72 7 [3,6,1,0,0,5,4,0,0,2] [] [] t15147 = true := by
  decide +kernel
def t15146 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t15146_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,4,0,0,2] [6] [] t15146 = true := by
  decide +kernel
def t15145 : CertTree := (.branch false t34203 [(1,t34204),(3,t34205),(5,t34206),(7,t34207)])
theorem t15145_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,4,0,6,2] [] [] t15145 = true := by
  dsimp only [t15145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34203_ok,t34204_ok,t34205_ok,t34206_ok,t34207_ok]
  decide +kernel
def t15144 : CertTree := (.branch false t34198 [(1,t34199),(3,t34200),(5,t34201),(8,t34202)])
theorem t15144_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,4,6,0,2] [] [] t15144 = true := by
  dsimp only [t15144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34198_ok,t34199_ok,t34200_ok,t34201_ok,t34202_ok]
  decide +kernel
def t15143 : CertTree := (.branch false t34193 [(1,t34194),(3,t34195),(7,t34196),(8,t34197)])
theorem t15143_ok : checkTreeNode 11 72 7 [3,0,1,0,5,6,4,0,0,2] [] [] t15143 = true := by
  dsimp only [t15143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34193_ok,t34194_ok,t34195_ok,t34196_ok,t34197_ok]
  decide +kernel
def t15142 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882),(1,p 0xaa2420e)] [])
theorem t15142_ok : checkTreeNode 11 72 7 [3,0,1,6,5,0,4,0,0,2] [] [] t15142 = true := by
  decide +kernel
def t15141 : CertTree := (.advance 1 3 t34192)
theorem t15141_ok : checkTreeNode 11 72 7 [3,6,1,0,5,0,4,0,0,2] [] [] t15141 = true := by
  dsimp only [t15141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34192_ok]
  decide +kernel
def t15140 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t15140_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,4,0,0,2] [6] [] t15140 = true := by
  decide +kernel
def t15139 : CertTree := (.branch false t34186 [(1,t34187),(4,t34188),(5,t34189),(7,t34190),(8,t34191)])
theorem t15139_ok : checkTreeNode 11 72 7 [3,0,1,5,0,0,4,0,0,2] [] [] t15139 = true := by
  dsimp only [t15139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34186_ok,t34187_ok,t34188_ok,t34189_ok,t34190_ok,t34191_ok]
  decide +kernel
def t15138 : CertTree := (.branch false t34180 [(3,t34181),(4,t34182),(5,t34183),(7,t34184),(8,t34185)])
theorem t15138_ok : checkTreeNode 11 72 7 [3,5,1,0,0,0,4,0,0,2] [] [] t15138 = true := by
  dsimp only [t15138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34180_ok,t34181_ok,t34182_ok,t34183_ok,t34184_ok,t34185_ok]
  decide +kernel
def t5156 : CertTree := (.branch false t15152 [(1,t15153),(3,t15154),(4,t15155),(5,t15156),(8,t15157)])
theorem t5156_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,4,5,0,2] [] [] t5156 = true := by
  dsimp only [t5156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15152_ok,t15153_ok,t15154_ok,t15155_ok,t15156_ok,t15157_ok]
  decide +kernel
def t5155 : CertTree := (.branch false t15146 [(1,t15147),(3,t15148),(4,t15149),(7,t15150),(8,t15151)])
theorem t5155_ok : checkTreeNode 11 72 6 [3,0,1,0,0,5,4,0,0,2] [] [] t5155 = true := by
  dsimp only [t5155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15146_ok,t15147_ok,t15148_ok,t15149_ok,t15150_ok,t15151_ok]
  decide +kernel
def t5154 : CertTree := (.branch false t15140 [(1,t15141),(3,t15142),(5,t15143),(7,t15144),(8,t15145)])
theorem t5154_ok : checkTreeNode 11 72 6 [3,0,1,0,5,0,4,0,0,2] [] [] t5154 = true := by
  dsimp only [t5154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15140_ok,t15141_ok,t15142_ok,t15143_ok,t15144_ok,t15145_ok]
  decide +kernel
def t5153 : CertTree := (.advance 2 4 t15139)
theorem t5153_ok : checkTreeNode 11 72 6 [3,0,1,5,0,0,4,0,0,2] [] [] t5153 = true := by
  dsimp only [t5153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15139_ok]
  decide +kernel
def t5152 : CertTree := (.advance 1 3 t15138)
theorem t5152_ok : checkTreeNode 11 72 6 [3,5,1,0,0,0,4,0,0,2] [] [] t5152 = true := by
  dsimp only [t5152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15138_ok]
  decide +kernel
end Pure11L72
