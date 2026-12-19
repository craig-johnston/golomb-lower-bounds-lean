import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207884 : CertTree := (.conflictDup 0 4 7 11)
theorem t207884_ok : checkTreeNode 12 85 15 [2,6,12,10,1,0,5,14,9,4,3] [] [] t207884 = true := by
  decide +kernel
def t207883 : CertTree := (.conflictDup 0 3 4 7)
theorem t207883_ok : checkTreeNode 12 85 15 [2,6,12,10,1,14,5,0,9,4,3] [] [] t207883 = true := by
  decide +kernel
def t207882 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t207882_ok : checkTreeNode 12 85 15 [2,6,12,10,1,0,5,0,9,4,3] [14] [] t207882 = true := by
  decide +kernel
def t201231 : CertTree := (.branch false t207882 [(5,t207883),(7,t207884)])
theorem t201231_ok : checkTreeNode 12 85 14 [2,6,12,10,1,0,5,0,9,4,3] [] [] t201231 = true := by
  dsimp only [t201231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207882_ok,t207883_ok,t207884_ok]
  decide +kernel
def t201230 : CertTree := (.conflictDup 4 7 8 10)
theorem t201230_ok : checkTreeNode 12 85 14 [2,6,0,9,1,11,5,0,13,4,3] [] [] t201230 = true := by
  decide +kernel
def t201229 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e34518828c2)] [])
theorem t201229_ok : checkTreeNode 12 85 14 [2,6,0,9,1,11,5,13,0,4,3] [] [] t201229 = true := by
  decide +kernel
def t201228 : CertTree := (.conflictDup 0 3 3 6)
theorem t201228_ok : checkTreeNode 12 85 14 [2,6,13,9,1,11,5,0,0,4,3] [] [] t201228 = true := by
  decide +kernel
def t201227 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t201227_ok : checkTreeNode 12 85 14 [2,6,0,9,1,11,5,0,0,4,3] [13] [] t201227 = true := by
  decide +kernel
def t185722 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t185722_ok : checkTreeNode 12 85 13 [2,6,0,10,1,0,5,12,9,4,3] [] [] t185722 = true := by
  decide +kernel
def t185721 : CertTree := (.conflictDup 4 6 8 10)
theorem t185721_ok : checkTreeNode 12 85 13 [2,6,0,10,1,12,5,0,9,4,3] [] [] t185721 = true := by
  decide +kernel
def t185720 : CertTree := (.advance 8 10 t201231)
theorem t185720_ok : checkTreeNode 12 85 13 [2,6,12,10,1,0,5,0,9,4,3] [] [] t185720 = true := by
  dsimp only [t185720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201231_ok]
  decide +kernel
def t185719 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185719_ok : checkTreeNode 12 85 13 [2,6,0,10,1,0,5,0,9,4,3] [12] [] t185719 = true := by
  decide +kernel
def t185718 : CertTree := (.conflictDup 4 7 8 10)
theorem t185718_ok : checkTreeNode 12 85 13 [2,6,0,0,1,10,5,9,12,4,3] [] [] t185718 = true := by
  decide +kernel
def t185717 : CertTree := (.dual 10003 [(566,p 0x172d2816938b4985a4a3c718830c2),(189,p 0x5cb4a0524e34618828c2)] [])
theorem t185717_ok : checkTreeNode 12 85 13 [2,6,0,12,1,10,5,9,0,4,3] [] [] t185717 = true := by
  decide +kernel
def t185716 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t185716_ok : checkTreeNode 12 85 13 [2,6,12,0,1,10,5,9,0,4,3] [] [] t185716 = true := by
  decide +kernel
def t185715 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185715_ok : checkTreeNode 12 85 13 [2,6,0,0,1,10,5,9,0,4,3] [12] [] t185715 = true := by
  decide +kernel
def t185714 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t185714_ok : checkTreeNode 12 85 13 [2,6,0,9,1,0,5,12,11,4,3] [] [] t185714 = true := by
  decide +kernel
def t185713 : CertTree := (.conflictDup 4 7 8 11)
theorem t185713_ok : checkTreeNode 12 85 13 [2,6,0,9,1,12,5,0,11,4,3] [] [] t185713 = true := by
  decide +kernel
def t185712 : CertTree := (.conflictDup 1 3 8 11)
theorem t185712_ok : checkTreeNode 12 85 13 [2,6,12,9,1,0,5,0,11,4,3] [] [] t185712 = true := by
  decide +kernel
def t185711 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185711_ok : checkTreeNode 12 85 13 [2,6,0,9,1,0,5,0,11,4,3] [12] [] t185711 = true := by
  decide +kernel
def t185710 : CertTree := (.branch false t201227 [(2,t201228),(7,t201229),(8,t201230)])
theorem t185710_ok : checkTreeNode 12 85 13 [2,6,0,9,1,11,5,0,0,4,3] [] [] t185710 = true := by
  dsimp only [t185710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201227_ok,t201228_ok,t201229_ok,t201230_ok]
  decide +kernel
def t185709 : CertTree := (.conflictDup 0 3 8 11)
theorem t185709_ok : checkTreeNode 12 85 13 [2,9,8,0,1,5,0,10,12,4,3] [] [] t185709 = true := by
  decide +kernel
def t185708 : CertTree := (.conflictDup 1 3 5 7)
theorem t185708_ok : checkTreeNode 12 85 13 [2,9,8,0,1,5,12,10,0,4,3] [] [] t185708 = true := by
  decide +kernel
def t185707 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t185707_ok : checkTreeNode 12 85 13 [2,9,8,12,1,5,0,10,0,4,3] [] [] t185707 = true := by
  decide +kernel
def t185706 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185706_ok : checkTreeNode 12 85 13 [2,9,8,0,1,5,0,10,0,4,3] [12] [] t185706 = true := by
  decide +kernel
def t185705 : CertTree := (.conflictDup 4 7 8 11)
theorem t185705_ok : checkTreeNode 12 85 13 [2,8,0,0,1,5,12,9,11,4,3] [] [] t185705 = true := by
  decide +kernel
def t185704 : CertTree := (.conflictDup 3 6 8 11)
theorem t185704_ok : checkTreeNode 12 85 13 [2,8,0,12,1,5,0,9,11,4,3] [] [] t185704 = true := by
  decide +kernel
def t185703 : CertTree := (.conflictDup 1 3 7 9)
theorem t185703_ok : checkTreeNode 12 85 13 [2,8,12,0,1,5,0,9,11,4,3] [] [] t185703 = true := by
  decide +kernel
def t185702 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185702_ok : checkTreeNode 12 85 13 [2,8,0,0,1,5,0,9,11,4,3] [12] [] t185702 = true := by
  decide +kernel
def t185701 : CertTree := (.conflictDup 1 3 8 11)
theorem t185701_ok : checkTreeNode 12 85 13 [2,8,11,0,1,5,0,9,12,4,3] [] [] t185701 = true := by
  decide +kernel
def t185700 : CertTree := (.conflictDup 0 3 6 8)
theorem t185700_ok : checkTreeNode 12 85 13 [2,8,11,0,1,5,12,9,0,4,3] [] [] t185700 = true := by
  decide +kernel
def t185699 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t185699_ok : checkTreeNode 12 85 13 [2,8,11,12,1,5,0,9,0,4,3] [] [] t185699 = true := by
  decide +kernel
def t185698 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185698_ok : checkTreeNode 12 85 13 [2,8,11,0,1,5,0,9,0,4,3] [12] [] t185698 = true := by
  decide +kernel
def t185697 : CertTree := (.conflictDup 0 3 8 11)
theorem t185697_ok : checkTreeNode 12 85 13 [2,8,9,0,1,5,0,11,12,4,3] [] [] t185697 = true := by
  decide +kernel
def t185696 : CertTree := (.conflictDup 1 3 5 7)
theorem t185696_ok : checkTreeNode 12 85 13 [2,8,9,0,1,5,12,11,0,4,3] [] [] t185696 = true := by
  decide +kernel
def t185695 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t185695_ok : checkTreeNode 12 85 13 [2,8,9,12,1,5,0,11,0,4,3] [] [] t185695 = true := by
  decide +kernel
def t185694 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185694_ok : checkTreeNode 12 85 13 [2,8,9,0,1,5,0,11,0,4,3] [12] [] t185694 = true := by
  decide +kernel
def t156898 : CertTree := (.conflictDup 5 7 8 11)
theorem t156898_ok : checkTreeNode 12 85 12 [2,6,0,0,1,11,5,10,9,4,3] [] [] t156898 = true := by
  decide +kernel
def t156897 : CertTree := (.dual 25 [(1,p 0x4c831439882c518828c2),(1,p 0x4c831439882c518820c2),(1,p 0x44731439882c518820c2)] [])
theorem t156897_ok : checkTreeNode 12 85 12 [2,6,0,11,1,0,5,10,9,4,3] [] [] t156897 = true := by
  decide +kernel
def t156896 : CertTree := (.conflictDup 0 3 7 9)
theorem t156896_ok : checkTreeNode 12 85 12 [2,6,11,0,1,0,5,10,9,4,3] [] [] t156896 = true := by
  decide +kernel
def t156895 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t156895_ok : checkTreeNode 12 85 12 [2,6,0,0,1,0,5,10,9,4,3] [11] [] t156895 = true := by
  decide +kernel
def t156894 : CertTree := (.branch false t185719 [(2,t185720),(5,t185721),(7,t185722)])
theorem t156894_ok : checkTreeNode 12 85 12 [2,6,0,10,1,0,5,0,9,4,3] [] [] t156894 = true := by
  dsimp only [t156894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185719_ok,t185720_ok,t185721_ok,t185722_ok]
  decide +kernel
def t156893 : CertTree := (.branch false t185715 [(2,t185716),(3,t185717),(8,t185718)])
theorem t156893_ok : checkTreeNode 12 85 12 [2,6,0,0,1,10,5,9,0,4,3] [] [] t156893 = true := by
  dsimp only [t156893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185715_ok,t185716_ok,t185717_ok,t185718_ok]
  decide +kernel
def t156892 : CertTree := (.conflictDup 0 3 8 11)
theorem t156892_ok : checkTreeNode 12 85 12 [2,6,10,0,1,0,5,9,11,4,3] [] [] t156892 = true := by
  decide +kernel
def t156891 : CertTree := (.conflictDup 1 3 5 7)
theorem t156891_ok : checkTreeNode 12 85 12 [2,6,10,0,1,11,5,9,0,4,3] [] [] t156891 = true := by
  decide +kernel
def t156890 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t156890_ok : checkTreeNode 12 85 12 [2,6,10,11,1,0,5,9,0,4,3] [] [] t156890 = true := by
  decide +kernel
def t156889 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156889_ok : checkTreeNode 12 85 12 [2,6,10,0,1,0,5,9,0,4,3] [11] [] t156889 = true := by
  decide +kernel
def t156888 : CertTree := (.branch false t185711 [(2,t185712),(5,t185713),(7,t185714)])
theorem t156888_ok : checkTreeNode 12 85 12 [2,6,0,9,1,0,5,0,11,4,3] [] [] t156888 = true := by
  dsimp only [t156888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185711_ok,t185712_ok,t185713_ok,t185714_ok]
  decide +kernel
def t156887 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t156887_ok : checkTreeNode 12 85 12 [2,6,0,9,1,0,5,11,0,4,3] [] [] t156887 = true := by
  decide +kernel
def t156886 : CertTree := (.advance 4 6 t185710)
theorem t156886_ok : checkTreeNode 12 85 12 [2,6,0,9,1,11,5,0,0,4,3] [] [] t156886 = true := by
  dsimp only [t156886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185710_ok]
  decide +kernel
def t156885 : CertTree := (.dual 9 [(1,p 0x175ca41c89062873103186)] [])
theorem t156885_ok : checkTreeNode 12 85 12 [2,6,11,9,1,0,5,0,0,4,3] [] [] t156885 = true := by
  decide +kernel
def t156884 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t156884_ok : checkTreeNode 12 85 12 [2,6,0,9,1,0,5,0,0,4,3] [11] [] t156884 = true := by
  decide +kernel
def t156883 : CertTree := (.branch false t185706 [(3,t185707),(6,t185708),(8,t185709)])
theorem t156883_ok : checkTreeNode 12 85 12 [2,9,8,0,1,5,0,10,0,4,3] [] [] t156883 = true := by
  dsimp only [t156883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185706_ok,t185707_ok,t185708_ok,t185709_ok]
  decide +kernel
def t156882 : CertTree := (.branch false t185702 [(2,t185703),(3,t185704),(6,t185705)])
theorem t156882_ok : checkTreeNode 12 85 12 [2,8,0,0,1,5,0,9,11,4,3] [] [] t156882 = true := by
  dsimp only [t156882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185702_ok,t185703_ok,t185704_ok,t185705_ok]
  decide +kernel
def t156881 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692913c618830c2)] [])
theorem t156881_ok : checkTreeNode 12 85 12 [2,8,0,0,1,5,11,9,0,4,3] [] [] t156881 = true := by
  decide +kernel
def t156880 : CertTree := (.dual 10 [(1,p 0x5cb4a0990730839439c834518828c2),(2,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t156880_ok : checkTreeNode 12 85 12 [2,8,0,11,1,5,0,9,0,4,3] [] [] t156880 = true := by
  decide +kernel
def t156879 : CertTree := (.branch false t185698 [(3,t185699),(6,t185700),(8,t185701)])
theorem t156879_ok : checkTreeNode 12 85 12 [2,8,11,0,1,5,0,9,0,4,3] [] [] t156879 = true := by
  dsimp only [t156879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185698_ok,t185699_ok,t185700_ok,t185701_ok]
  decide +kernel
def t156878 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156878_ok : checkTreeNode 12 85 12 [2,8,0,0,1,5,0,9,0,4,3] [11] [] t156878 = true := by
  decide +kernel
def t156877 : CertTree := (.dual 3 [(1,p 0x2678e73073943108)] [])
theorem t156877_ok : checkTreeNode 12 85 12 [2,8,9,0,1,5,0,0,11,4,3] [] [] t156877 = true := by
  decide +kernel
def t156876 : CertTree := (.branch false t185694 [(3,t185695),(6,t185696),(8,t185697)])
theorem t156876_ok : checkTreeNode 12 85 12 [2,8,9,0,1,5,0,11,0,4,3] [] [] t156876 = true := by
  dsimp only [t156876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185694_ok,t185695_ok,t185696_ok,t185697_ok]
  decide +kernel
def t156875 : CertTree := (.conflictDup 1 3 4 7)
theorem t156875_ok : checkTreeNode 12 85 12 [2,8,9,0,1,5,11,0,0,4,3] [] [] t156875 = true := by
  decide +kernel
def t156874 : CertTree := (.conflictDup 1 3 3 6)
theorem t156874_ok : checkTreeNode 12 85 12 [2,8,9,11,1,5,0,0,0,4,3] [] [] t156874 = true := by
  decide +kernel
def t156873 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t156873_ok : checkTreeNode 12 85 12 [2,8,9,0,1,5,0,0,0,4,3] [11] [] t156873 = true := by
  decide +kernel
def t116930 : CertTree := (.conflictDup 0 3 8 11)
theorem t116930_ok : checkTreeNode 12 85 11 [2,9,6,0,1,0,5,8,10,4,3] [] [] t116930 = true := by
  decide +kernel
def t116929 : CertTree := (.conflictDup 1 3 5 7)
theorem t116929_ok : checkTreeNode 12 85 11 [2,9,6,0,1,10,5,8,0,4,3] [] [] t116929 = true := by
  decide +kernel
def t116928 : CertTree := (.conflictDup 0 2 3 5)
theorem t116928_ok : checkTreeNode 12 85 11 [2,9,6,10,1,0,5,8,0,4,3] [] [] t116928 = true := by
  decide +kernel
def t116927 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t116927_ok : checkTreeNode 12 85 11 [2,9,6,0,1,0,5,8,0,4,3] [10] [] t116927 = true := by
  decide +kernel
def t116926 : CertTree := (.branch false t156895 [(2,t156896),(3,t156897),(5,t156898)])
theorem t116926_ok : checkTreeNode 12 85 11 [2,6,0,0,1,0,5,10,9,4,3] [] [] t116926 = true := by
  dsimp only [t116926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156895_ok,t156896_ok,t156897_ok,t156898_ok]
  decide +kernel
def t116925 : CertTree := (.conflictDup 4 7 8 11)
theorem t116925_ok : checkTreeNode 12 85 11 [2,6,0,0,1,10,5,0,9,4,3] [] [] t116925 = true := by
  decide +kernel
def t116924 : CertTree := (.advance 3 5 t156894)
theorem t116924_ok : checkTreeNode 12 85 11 [2,6,0,10,1,0,5,0,9,4,3] [] [] t116924 = true := by
  dsimp only [t116924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156894_ok]
  decide +kernel
def t116923 : CertTree := (.conflictDup 1 3 8 11)
theorem t116923_ok : checkTreeNode 12 85 11 [2,6,10,0,1,0,5,0,9,4,3] [] [] t116923 = true := by
  decide +kernel
def t116922 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t116922_ok : checkTreeNode 12 85 11 [2,6,0,0,1,0,5,0,9,4,3] [10] [] t116922 = true := by
  decide +kernel
def t116921 : CertTree := (.conflictDup 6 8 8 10)
theorem t116921_ok : checkTreeNode 12 85 11 [2,6,0,0,1,0,5,9,10,4,3] [] [] t116921 = true := by
  decide +kernel
def t116920 : CertTree := (.advance 4 6 t156893)
theorem t116920_ok : checkTreeNode 12 85 11 [2,6,0,0,1,10,5,9,0,4,3] [] [] t116920 = true := by
  dsimp only [t116920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156893_ok]
  decide +kernel
def t116919 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t116919_ok : checkTreeNode 12 85 11 [2,6,0,10,1,0,5,9,0,4,3] [] [] t116919 = true := by
  decide +kernel
def t116918 : CertTree := (.branch false t156889 [(3,t156890),(5,t156891),(8,t156892)])
theorem t116918_ok : checkTreeNode 12 85 11 [2,6,10,0,1,0,5,9,0,4,3] [] [] t116918 = true := by
  dsimp only [t116918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156889_ok,t156890_ok,t156891_ok,t156892_ok]
  decide +kernel
def t116917 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t116917_ok : checkTreeNode 12 85 11 [2,6,0,0,1,0,5,9,0,4,3] [10] [] t116917 = true := by
  decide +kernel
def t116916 : CertTree := (.branch false t156884 [(2,t156885),(5,t156886),(7,t156887),(8,t156888)])
theorem t116916_ok : checkTreeNode 12 85 11 [2,6,0,9,1,0,5,0,0,4,3] [] [] t116916 = true := by
  dsimp only [t116916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156884_ok,t156885_ok,t156886_ok,t156887_ok,t156888_ok]
  decide +kernel
def t116915 : CertTree := (.conflictDup 0 3 8 11)
theorem t116915_ok : checkTreeNode 12 85 11 [2,6,9,0,1,0,5,0,10,4,3] [] [] t116915 = true := by
  decide +kernel
def t116914 : CertTree := (.conflictDup 1 3 6 8)
theorem t116914_ok : checkTreeNode 12 85 11 [2,6,9,0,1,0,5,10,0,4,3] [] [] t116914 = true := by
  decide +kernel
def t116913 : CertTree := (.conflictDup 1 3 5 7)
theorem t116913_ok : checkTreeNode 12 85 11 [2,6,9,0,1,10,5,0,0,4,3] [] [] t116913 = true := by
  decide +kernel
def t116912 : CertTree := (.dual 33 [(1,p 0x175ca41c89062873103186),(1,p 0xbae4a0e4473143988),(2,p 0xbae4a0e4473143188),(1,p 0xba6420e3c73143188)] [])
theorem t116912_ok : checkTreeNode 12 85 11 [2,6,9,10,1,0,5,0,0,4,3] [] [] t116912 = true := by
  decide +kernel
def t116911 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t116911_ok : checkTreeNode 12 85 11 [2,6,9,0,1,0,5,0,0,4,3] [10] [] t116911 = true := by
  decide +kernel
def t116910 : CertTree := (.conflictDup 1 3 8 11)
theorem t116910_ok : checkTreeNode 12 85 11 [2,9,8,0,1,5,0,0,10,4,3] [] [] t116910 = true := by
  decide +kernel
def t116909 : CertTree := (.advance 0 2 t156883)
theorem t116909_ok : checkTreeNode 12 85 11 [2,9,8,0,1,5,0,10,0,4,3] [] [] t116909 = true := by
  dsimp only [t116909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156883_ok]
  decide +kernel
def t116908 : CertTree := (.dual 10006 [(417,p 0x5d72d0716830b41489041872083902),(1250,p 0x1744841c2908)] [])
theorem t116908_ok : checkTreeNode 12 85 11 [2,9,8,0,1,5,10,0,0,4,3] [] [] t116908 = true := by
  decide +kernel
def t116907 : CertTree := (.conflictDup 0 2 3 5)
theorem t116907_ok : checkTreeNode 12 85 11 [2,9,8,10,1,5,0,0,0,4,3] [] [] t116907 = true := by
  decide +kernel
def t116906 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t116906_ok : checkTreeNode 12 85 11 [2,9,8,0,1,5,0,0,0,4,3] [10] [] t116906 = true := by
  decide +kernel
def t116905 : CertTree := (.branch false t156878 [(2,t156879),(3,t156880),(6,t156881),(8,t156882)])
theorem t116905_ok : checkTreeNode 12 85 11 [2,8,0,0,1,5,0,9,0,4,3] [] [] t116905 = true := by
  dsimp only [t116905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156878_ok,t156879_ok,t156880_ok,t156881_ok,t156882_ok]
  decide +kernel
def t116904 : CertTree := (.branch false t156873 [(3,t156874),(6,t156875),(7,t156876),(8,t156877)])
theorem t116904_ok : checkTreeNode 12 85 11 [2,8,9,0,1,5,0,0,0,4,3] [] [] t116904 = true := by
  dsimp only [t116904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156873_ok,t156874_ok,t156875_ok,t156876_ok,t156877_ok]
  decide +kernel
def t77890 : CertTree := (.conflictDup 6 8 8 10)
theorem t77890_ok : checkTreeNode 12 85 10 [2,0,6,0,1,0,5,8,9,4,3] [] [] t77890 = true := by
  decide +kernel
def t77889 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0x1884)] [])
theorem t77889_ok : checkTreeNode 12 85 10 [2,0,6,0,1,9,5,8,0,4,3] [] [] t77889 = true := by
  decide +kernel
def t77888 : CertTree := (.dual 10002 [(531,p 0x5cb4a05a4e4c8314398818c3162882),(439,p 0x5cb4a04a4e447314398818c3162882),(151,p 0x1729281a318a18c40a1082),(19,p 0x1725281a318a18c40a1082),(15,p 0x1525281a318a18c40a1082),(19,p 0x29291a318a18c40a1082),(351,p 0x525218c60a1082),(215,p 0x18c60a1082),(351,p 0xa1082)] [])
theorem t77888_ok : checkTreeNode 12 85 10 [2,0,6,9,1,0,5,8,0,4,3] [] [] t77888 = true := by
  decide +kernel
def t77887 : CertTree := (.branch false t116927 [(3,t116928),(5,t116929),(8,t116930)])
theorem t77887_ok : checkTreeNode 12 85 10 [2,9,6,0,1,0,5,8,0,4,3] [] [] t77887 = true := by
  dsimp only [t77887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116927_ok,t116928_ok,t116929_ok,t116930_ok]
  decide +kernel
def t77886 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t77886_ok : checkTreeNode 12 85 10 [2,0,6,0,1,0,5,8,0,4,3] [9] [] t77886 = true := by
  decide +kernel
def t77885 : CertTree := (.conflictDup 0 3 8 11)
theorem t77885_ok : checkTreeNode 12 85 10 [2,8,6,0,1,0,5,0,9,4,3] [] [] t77885 = true := by
  decide +kernel
def t77884 : CertTree := (.conflictDup 1 3 6 8)
theorem t77884_ok : checkTreeNode 12 85 10 [2,8,6,0,1,0,5,9,0,4,3] [] [] t77884 = true := by
  decide +kernel
def t77883 : CertTree := (.conflictDup 1 3 5 7)
theorem t77883_ok : checkTreeNode 12 85 10 [2,8,6,0,1,9,5,0,0,4,3] [] [] t77883 = true := by
  decide +kernel
def t77882 : CertTree := (.conflictDup 0 2 3 5)
theorem t77882_ok : checkTreeNode 12 85 10 [2,8,6,9,1,0,5,0,0,4,3] [] [] t77882 = true := by
  decide +kernel
def t77881 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t77881_ok : checkTreeNode 12 85 10 [2,8,6,0,1,0,5,0,0,4,3] [9] [] t77881 = true := by
  decide +kernel
def t77880 : CertTree := (.branch false t116922 [(2,t116923),(3,t116924),(5,t116925),(7,t116926)])
theorem t77880_ok : checkTreeNode 12 85 10 [2,6,0,0,1,0,5,0,9,4,3] [] [] t77880 = true := by
  dsimp only [t77880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116922_ok,t116923_ok,t116924_ok,t116925_ok,t116926_ok]
  decide +kernel
def t77879 : CertTree := (.branch false t116917 [(2,t116918),(3,t116919),(5,t116920),(8,t116921)])
theorem t77879_ok : checkTreeNode 12 85 10 [2,6,0,0,1,0,5,9,0,4,3] [] [] t77879 = true := by
  dsimp only [t77879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116917_ok,t116918_ok,t116919_ok,t116920_ok,t116921_ok]
  decide +kernel
def t77878 : CertTree := (.dual 9994 [(169,p 0xbae5a0e2d061682913c718830c2),(170,p 0xbae5a0e29061482913c718830c2),(169,p 0xbae5a0e29061482913c618830c2),(1017,p 0x2e890838b1c318818c2)] [])
theorem t77878_ok : checkTreeNode 12 85 10 [2,6,0,0,1,9,5,0,0,4,3] [] [] t77878 = true := by
  decide +kernel
def t77877 : CertTree := (.advance 3 5 t116916)
theorem t77877_ok : checkTreeNode 12 85 10 [2,6,0,9,1,0,5,0,0,4,3] [] [] t77877 = true := by
  dsimp only [t77877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116916_ok]
  decide +kernel
def t77876 : CertTree := (.branch false t116911 [(3,t116912),(5,t116913),(7,t116914),(8,t116915)])
theorem t77876_ok : checkTreeNode 12 85 10 [2,6,9,0,1,0,5,0,0,4,3] [] [] t77876 = true := by
  dsimp only [t77876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116911_ok,t116912_ok,t116913_ok,t116914_ok,t116915_ok]
  decide +kernel
def t77875 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77875_ok : checkTreeNode 12 85 10 [2,6,0,0,1,0,5,0,0,4,3] [9] [] t77875 = true := by
  decide +kernel
def t77874 : CertTree := (.dual 10001 [(645,p 0x5d120e610728d18830e1882),(968,p 0x5511ce60e728d14830e1882),(645,p 0x133c739839ca14840e1882),(323,p 0x111ce70e1082)] [])
theorem t77874_ok : checkTreeNode 12 85 10 [2,0,8,0,1,5,0,0,9,4,3] [] [] t77874 = true := by
  decide +kernel
def t77873 : CertTree := (.dual 6 [(1,p 0xb96941120e610728d18830e1882)] [])
theorem t77873_ok : checkTreeNode 12 85 10 [2,0,8,0,1,5,0,9,0,4,3] [] [] t77873 = true := by
  decide +kernel
def t77872 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t77872_ok : checkTreeNode 12 85 10 [2,0,8,0,1,5,9,0,0,4,3] [] [] t77872 = true := by
  decide +kernel
def t77871 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t77871_ok : checkTreeNode 12 85 10 [2,0,8,9,1,5,0,0,0,4,3] [] [] t77871 = true := by
  decide +kernel
def t77870 : CertTree := (.branch false t116906 [(3,t116907),(6,t116908),(7,t116909),(8,t116910)])
theorem t77870_ok : checkTreeNode 12 85 10 [2,9,8,0,1,5,0,0,0,4,3] [] [] t77870 = true := by
  dsimp only [t77870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116906_ok,t116907_ok,t116908_ok,t116909_ok,t116910_ok]
  decide +kernel
def t77869 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t77869_ok : checkTreeNode 12 85 10 [2,0,8,0,1,5,0,0,0,4,3] [9] [] t77869 = true := by
  decide +kernel
def t77868 : CertTree := (.dual 3 [(1,p 0x4cf1ce60e728d1c318818c2)] [])
theorem t77868_ok : checkTreeNode 12 85 10 [2,8,0,0,1,5,0,0,9,4,3] [] [] t77868 = true := by
  decide +kernel
def t77867 : CertTree := (.advance 0 2 t116905)
theorem t77867_ok : checkTreeNode 12 85 10 [2,8,0,0,1,5,0,9,0,4,3] [] [] t77867 = true := by
  dsimp only [t77867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116905_ok]
  decide +kernel
def t77866 : CertTree := (.dual 9994 [(169,p 0xbae5a0e2d061682913c718830c2),(170,p 0xbae5a0e29061482913c718830c2),(169,p 0xbae5a0e29061482913c618830c2),(1017,p 0x2e890838b1c318818c2)] [])
theorem t77866_ok : checkTreeNode 12 85 10 [2,8,0,0,1,5,9,0,0,4,3] [] [] t77866 = true := by
  decide +kernel
def t77865 : CertTree := (.conflictDup 0 2 3 5)
theorem t77865_ok : checkTreeNode 12 85 10 [2,8,0,9,1,5,0,0,0,4,3] [] [] t77865 = true := by
  decide +kernel
def t77864 : CertTree := (.advance 0 2 t116904)
theorem t77864_ok : checkTreeNode 12 85 10 [2,8,9,0,1,5,0,0,0,4,3] [] [] t77864 = true := by
  dsimp only [t77864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116904_ok]
  decide +kernel
def t77863 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t77863_ok : checkTreeNode 12 85 10 [2,8,0,0,1,5,0,0,0,4,3] [9] [] t77863 = true := by
  decide +kernel
def t42247 : CertTree := (.conflictDup 6 8 8 11)
theorem t42247_ok : checkTreeNode 12 85 9 [2,0,0,0,1,0,5,8,6,4,3] [] [] t42247 = true := by
  decide +kernel
def t42246 : CertTree := (.conflictDup 5 7 8 11)
theorem t42246_ok : checkTreeNode 12 85 9 [2,0,0,0,1,8,5,0,6,4,3] [] [] t42246 = true := by
  decide +kernel
def t42245 : CertTree := (.dual 9998 [(882,p 0x5cb41c99062873106962882),(294,p 0x421034631438a1082),(148,p 0x34631438a1082),(294,p 0x631838a1082),(441,p 0x38a1082),(294,p 0xa1082)] [])
theorem t42245_ok : checkTreeNode 12 85 9 [2,0,0,8,1,0,5,0,6,4,3] [] [] t42245 = true := by
  decide +kernel
def t42244 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42244_ok : checkTreeNode 12 85 9 [2,0,8,0,1,0,5,0,6,4,3] [] [] t42244 = true := by
  decide +kernel
def t42243 : CertTree := (.conflictDup 0 2 8 10)
theorem t42243_ok : checkTreeNode 12 85 9 [2,8,0,0,1,0,5,0,6,4,3] [] [] t42243 = true := by
  decide +kernel
def t42242 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42242_ok : checkTreeNode 12 85 9 [2,0,0,0,1,0,5,0,6,4,3] [8] [] t42242 = true := by
  decide +kernel
def t42241 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42241_ok : checkTreeNode 12 85 9 [2,0,6,0,1,0,5,0,8,4,3] [] [] t42241 = true := by
  decide +kernel
def t42240 : CertTree := (.branch false t77886 [(1,t77887),(3,t77888),(5,t77889),(8,t77890)])
theorem t42240_ok : checkTreeNode 12 85 9 [2,0,6,0,1,0,5,8,0,4,3] [] [] t42240 = true := by
  dsimp only [t42240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77886_ok,t77887_ok,t77888_ok,t77889_ok,t77890_ok]
  decide +kernel
def t42239 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t42239_ok : checkTreeNode 12 85 9 [2,0,6,0,1,8,5,0,0,4,3] [] [] t42239 = true := by
  decide +kernel
def t42238 : CertTree := (.dual 10000 [(106,p 0xbae5a0e5cb314418820c31e3882),(639,p 0x5d72d0722418a1cc4162882),(851,p 0x2e890838f18c50e1882),(106,p 0x25290a1082)] [])
theorem t42238_ok : checkTreeNode 12 85 9 [2,0,6,8,1,0,5,0,0,4,3] [] [] t42238 = true := by
  decide +kernel
def t42237 : CertTree := (.branch false t77881 [(3,t77882),(5,t77883),(7,t77884),(8,t77885)])
theorem t42237_ok : checkTreeNode 12 85 9 [2,8,6,0,1,0,5,0,0,4,3] [] [] t42237 = true := by
  dsimp only [t42237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77881_ok,t77882_ok,t77883_ok,t77884_ok,t77885_ok]
  decide +kernel
def t42236 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42236_ok : checkTreeNode 12 85 9 [2,0,6,0,1,0,5,0,0,4,3] [8] [] t42236 = true := by
  decide +kernel
def t42235 : CertTree := (.branch false t77875 [(2,t77876),(3,t77877),(5,t77878),(7,t77879),(8,t77880)])
theorem t42235_ok : checkTreeNode 12 85 9 [2,6,0,0,1,0,5,0,0,4,3] [] [] t42235 = true := by
  dsimp only [t42235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77875_ok,t77876_ok,t77877_ok,t77878_ok,t77879_ok,t77880_ok]
  decide +kernel
def t42234 : CertTree := (.dual 10001 [(417,p 0xba241cc20e51a58e1882),(416,p 0xba239cc1ce51a58e1882),(417,p 0xaa239cc1ce51a58e1882),(417,p 0xaa239cc1ce51a38e1882),(833,p 0x99e39cc1ce51a38e1882)] [])
theorem t42234_ok : checkTreeNode 12 85 9 [2,0,0,0,1,5,0,0,8,4,3] [] [] t42234 = true := by
  decide +kernel
def t42233 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e51a68e1882)] [])
theorem t42233_ok : checkTreeNode 12 85 9 [2,0,0,0,1,5,0,8,0,4,3] [] [] t42233 = true := by
  decide +kernel
def t42232 : CertTree := (.dual 9998 [(294,p 0x175cb41c520c29052279a3082),(294,p 0x175ca41c4a0c25051e69a3082),(294,p 0x5d321071a38e1882),(294,p 0x1725081a38e1882),(883,p 0x4c842038a1082)] [])
theorem t42232_ok : checkTreeNode 12 85 9 [2,0,0,0,1,5,8,0,0,4,3] [] [] t42232 = true := by
  decide +kernel
def t42231 : CertTree := (.dual 9998 [(294,p 0x175d728e614728839079a3082),(294,p 0x175d524e612728739069a3082),(294,p 0xba688e730739438e1882),(294,p 0xba678e730739438e1882),(883,p 0x4c842038a1082)] [])
theorem t42231_ok : checkTreeNode 12 85 9 [2,0,0,8,1,5,0,0,0,4,3] [] [] t42231 = true := by
  decide +kernel
def t42230 : CertTree := (.branch false t77869 [(1,t77870),(3,t77871),(6,t77872),(7,t77873),(8,t77874)])
theorem t42230_ok : checkTreeNode 12 85 9 [2,0,8,0,1,5,0,0,0,4,3] [] [] t42230 = true := by
  dsimp only [t42230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77869_ok,t77870_ok,t77871_ok,t77872_ok,t77873_ok,t77874_ok]
  decide +kernel
def t42229 : CertTree := (.branch false t77863 [(2,t77864),(3,t77865),(6,t77866),(7,t77867),(8,t77868)])
theorem t42229_ok : checkTreeNode 12 85 9 [2,8,0,0,1,5,0,0,0,4,3] [] [] t42229 = true := by
  dsimp only [t42229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77863_ok,t77864_ok,t77865_ok,t77866_ok,t77867_ok,t77868_ok]
  decide +kernel
def t42228 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e6962882),(1,p 0x2eba641cc1ce51a5922082),(2,p 0x2eba241cc1ce51a4922082),(3,p 0x174511ce61638e1882),(1,p 0x2239ce10840a1082)] [])
theorem t42228_ok : checkTreeNode 12 85 9 [2,0,0,0,1,5,0,0,0,4,3] [8] [] t42228 = true := by
  decide +kernel
def t21071 : CertTree := (.branch false t42242 [(1,t42243),(2,t42244),(3,t42245),(5,t42246),(7,t42247)])
theorem t21071_ok : checkTreeNode 12 85 8 [2,0,0,0,1,0,5,0,6,4,3] [] [] t21071 = true := by
  dsimp only [t21071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42242_ok,t42243_ok,t42244_ok,t42245_ok,t42246_ok,t42247_ok]
  decide +kernel
def t21070 : CertTree := (.branch false t42236 [(1,t42237),(3,t42238),(5,t42239),(7,t42240),(8,t42241)])
theorem t21070_ok : checkTreeNode 12 85 8 [2,0,6,0,1,0,5,0,0,4,3] [] [] t21070 = true := by
  dsimp only [t21070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42236_ok,t42237_ok,t42238_ok,t42239_ok,t42240_ok,t42241_ok]
  decide +kernel
def t21069 : CertTree := (.advance 0 2 t42235)
theorem t21069_ok : checkTreeNode 12 85 8 [2,6,0,0,1,0,5,0,0,4,3] [] [] t21069 = true := by
  dsimp only [t21069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42235_ok]
  decide +kernel
def t21068 : CertTree := (.branch false t42228 [(1,t42229),(2,t42230),(3,t42231),(6,t42232),(7,t42233),(8,t42234)])
theorem t21068_ok : checkTreeNode 12 85 8 [2,0,0,0,1,5,0,0,0,4,3] [] [] t21068 = true := by
  dsimp only [t21068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42228_ok,t42229_ok,t42230_ok,t42231_ok,t42232_ok,t42233_ok,t42234_ok]
  decide +kernel
def t10004 : CertTree := (.advance 9 11 t21071)
theorem t10004_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,5,0,6,4,3] [] [] t10004 = true := by
  dsimp only [t10004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21071_ok]
  decide +kernel
def t10003 : CertTree := (.dual 10003 [(513,p 0x172d2816939324c5226962882),(256,p 0x172d2816939120c51e5962882),(257,p 0x172d2814939120c51a58e1882),(1282,p 0x38a1082),(256,p 0x1084)] [])
theorem t10003_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,5,6,0,4,3] [] [] t10003 = true := by
  decide +kernel
def t10002 : CertTree := (.conflictDup 4 6 9 11)
theorem t10002_ok : checkTreeNode 12 85 7 [2,0,0,0,1,6,5,0,0,4,3] [] [] t10002 = true := by
  decide +kernel
def t10001 : CertTree := (.conflictDup 3 5 9 11)
theorem t10001_ok : checkTreeNode 12 85 7 [2,0,0,6,1,0,5,0,0,4,3] [] [] t10001 = true := by
  decide +kernel
def t10000 : CertTree := (.advance 9 11 t21070)
theorem t10000_ok : checkTreeNode 12 85 7 [2,0,6,0,1,0,5,0,0,4,3] [] [] t10000 = true := by
  dsimp only [t10000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21070_ok]
  decide +kernel
def t9999 : CertTree := (.advance 9 11 t21069)
theorem t9999_ok : checkTreeNode 12 85 7 [2,6,0,0,1,0,5,0,0,4,3] [] [] t9999 = true := by
  dsimp only [t9999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21069_ok]
  decide +kernel
def t9998 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t9998_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,5,0,0,4,3] [6] [] t9998 = true := by
  decide +kernel
def t9997 : CertTree := (.advance 9 11 t21068)
theorem t9997_ok : checkTreeNode 12 85 7 [2,0,0,0,1,5,0,0,0,4,3] [] [] t9997 = true := by
  dsimp only [t9997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21068_ok]
  decide +kernel
def t4017 : CertTree := (.branch false t9998 [(1,t9999),(2,t10000),(3,t10001),(5,t10002),(7,t10003),(8,t10004)])
theorem t4017_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,5,0,0,4,3] [] [] t4017 = true := by
  dsimp only [t4017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9998_ok,t9999_ok,t10000_ok,t10001_ok,t10002_ok,t10003_ok,t10004_ok]
  decide +kernel
def t4016 : CertTree := (.advance 4 6 t9997)
theorem t4016_ok : checkTreeNode 12 85 6 [2,0,0,0,1,5,0,0,0,4,3] [] [] t4016 = true := by
  dsimp only [t4016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9997_ok]
  decide +kernel
end Pure12L85
