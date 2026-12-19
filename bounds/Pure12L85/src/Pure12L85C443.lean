import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201671 : CertTree := (.conflictDup 1 3 7 9)
theorem t201671_ok : checkTreeNode 12 85 15 [1,2,14,9,8,13,7,12,4,6,5] [] [] t201671 = true := by
  decide +kernel
def t201670 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t201670_ok : checkTreeNode 12 85 15 [1,2,0,9,8,13,7,12,4,6,5] [14] [] t201670 = true := by
  decide +kernel
def t186744 : CertTree := (.conflictDup 5 7 8 11)
theorem t186744_ok : checkTreeNode 12 85 14 [1,2,0,5,9,6,13,10,8,4,7] [] [] t186744 = true := by
  decide +kernel
def t186743 : CertTree := (.conflictDup 1 5 7 11)
theorem t186743_ok : checkTreeNode 12 85 14 [1,2,13,5,9,6,0,10,8,4,7] [] [] t186743 = true := by
  decide +kernel
def t186742 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186742_ok : checkTreeNode 12 85 14 [1,2,0,5,9,6,0,10,8,4,7] [13] [] t186742 = true := by
  decide +kernel
def t186741 : CertTree := (.conflictDup 4 7 7 10)
theorem t186741_ok : checkTreeNode 12 85 14 [1,2,0,5,9,6,10,13,8,4,7] [] [] t186741 = true := by
  decide +kernel
def t186740 : CertTree := (.conflictDup 0 3 5 7)
theorem t186740_ok : checkTreeNode 12 85 14 [1,2,13,5,9,6,10,0,8,4,7] [] [] t186740 = true := by
  decide +kernel
def t186739 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186739_ok : checkTreeNode 12 85 14 [1,2,0,5,9,6,10,0,8,4,7] [13] [] t186739 = true := by
  decide +kernel
def t186738 : CertTree := (.branch false t201670 [(2,t201671)])
theorem t186738_ok : checkTreeNode 12 85 14 [1,2,0,9,8,13,7,12,4,6,5] [] [] t186738 = true := by
  dsimp only [t186738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201670_ok,t201671_ok]
  decide +kernel
def t186737 : CertTree := (.conflictDup 1 3 8 11)
theorem t186737_ok : checkTreeNode 12 85 14 [1,2,13,9,8,0,7,12,4,6,5] [] [] t186737 = true := by
  decide +kernel
def t186736 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186736_ok : checkTreeNode 12 85 14 [1,2,0,9,8,0,7,12,4,6,5] [13] [] t186736 = true := by
  decide +kernel
def t186735 : CertTree := (.conflictDup 3 5 7 9)
theorem t186735_ok : checkTreeNode 12 85 14 [1,2,0,9,8,12,7,13,4,6,5] [] [] t186735 = true := by
  decide +kernel
def t186734 : CertTree := (.conflictDup 1 3 8 11)
theorem t186734_ok : checkTreeNode 12 85 14 [1,2,13,9,8,12,7,0,4,6,5] [] [] t186734 = true := by
  decide +kernel
def t186733 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186733_ok : checkTreeNode 12 85 14 [1,2,0,9,8,12,7,0,4,6,5] [13] [] t186733 = true := by
  decide +kernel
def t186732 : CertTree := (.conflictDup 4 7 7 11)
theorem t186732_ok : checkTreeNode 12 85 14 [1,2,0,8,12,9,7,13,4,6,5] [] [] t186732 = true := by
  decide +kernel
def t186731 : CertTree := (.conflictDup 1 3 8 11)
theorem t186731_ok : checkTreeNode 12 85 14 [1,2,13,8,12,9,7,0,4,6,5] [] [] t186731 = true := by
  decide +kernel
def t186730 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186730_ok : checkTreeNode 12 85 14 [1,2,0,8,12,9,7,0,4,6,5] [13] [] t186730 = true := by
  decide +kernel
def t186729 : CertTree := (.conflictDup 4 6 7 10)
theorem t186729_ok : checkTreeNode 12 85 14 [1,2,0,8,9,13,7,12,4,6,5] [] [] t186729 = true := by
  decide +kernel
def t186728 : CertTree := (.conflictDup 1 3 8 11)
theorem t186728_ok : checkTreeNode 12 85 14 [1,2,13,8,9,0,7,12,4,6,5] [] [] t186728 = true := by
  decide +kernel
def t186727 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186727_ok : checkTreeNode 12 85 14 [1,2,0,8,9,0,7,12,4,6,5] [13] [] t186727 = true := by
  decide +kernel
def t186726 : CertTree := (.conflictDup 4 7 7 11)
theorem t186726_ok : checkTreeNode 12 85 14 [1,2,0,8,9,12,7,13,4,6,5] [] [] t186726 = true := by
  decide +kernel
def t186725 : CertTree := (.conflictDup 1 3 8 11)
theorem t186725_ok : checkTreeNode 12 85 14 [1,2,13,8,9,12,7,0,4,6,5] [] [] t186725 = true := by
  decide +kernel
def t186724 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186724_ok : checkTreeNode 12 85 14 [1,2,0,8,9,12,7,0,4,6,5] [13] [] t186724 = true := by
  decide +kernel
def t186723 : CertTree := (.conflictDup 4 7 7 11)
theorem t186723_ok : checkTreeNode 12 85 14 [1,2,0,8,12,7,9,13,4,6,5] [] [] t186723 = true := by
  decide +kernel
def t186722 : CertTree := (.conflictDup 1 3 8 11)
theorem t186722_ok : checkTreeNode 12 85 14 [1,2,13,8,12,7,9,0,4,6,5] [] [] t186722 = true := by
  decide +kernel
def t186721 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186721_ok : checkTreeNode 12 85 14 [1,2,0,8,12,7,9,0,4,6,5] [13] [] t186721 = true := by
  decide +kernel
def t186720 : CertTree := (.conflictDup 4 7 7 11)
theorem t186720_ok : checkTreeNode 12 85 14 [1,2,0,8,9,7,12,13,4,6,5] [] [] t186720 = true := by
  decide +kernel
def t186719 : CertTree := (.conflictDup 1 3 8 11)
theorem t186719_ok : checkTreeNode 12 85 14 [1,2,13,8,9,7,12,0,4,6,5] [] [] t186719 = true := by
  decide +kernel
def t186718 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186718_ok : checkTreeNode 12 85 14 [1,2,0,8,9,7,12,0,4,6,5] [13] [] t186718 = true := by
  decide +kernel
def t186717 : CertTree := (.conflictDup 3 6 7 11)
theorem t186717_ok : checkTreeNode 12 85 14 [1,2,0,9,7,12,8,13,4,6,5] [] [] t186717 = true := by
  decide +kernel
def t186716 : CertTree := (.conflictDup 1 3 8 11)
theorem t186716_ok : checkTreeNode 12 85 14 [1,2,13,9,7,12,8,0,4,6,5] [] [] t186716 = true := by
  decide +kernel
def t186715 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186715_ok : checkTreeNode 12 85 14 [1,2,0,9,7,12,8,0,4,6,5] [13] [] t186715 = true := by
  decide +kernel
def t186714 : CertTree := (.conflictDup 3 6 7 11)
theorem t186714_ok : checkTreeNode 12 85 14 [1,2,0,7,12,9,8,13,4,6,5] [] [] t186714 = true := by
  decide +kernel
def t186713 : CertTree := (.conflictDup 1 3 8 11)
theorem t186713_ok : checkTreeNode 12 85 14 [1,2,13,7,12,9,8,0,4,6,5] [] [] t186713 = true := by
  decide +kernel
def t186712 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186712_ok : checkTreeNode 12 85 14 [1,2,0,7,12,9,8,0,4,6,5] [13] [] t186712 = true := by
  decide +kernel
def t186711 : CertTree := (.conflictDup 3 6 7 11)
theorem t186711_ok : checkTreeNode 12 85 14 [1,2,0,7,9,12,8,13,4,6,5] [] [] t186711 = true := by
  decide +kernel
def t186710 : CertTree := (.conflictDup 1 3 8 11)
theorem t186710_ok : checkTreeNode 12 85 14 [1,2,13,7,9,12,8,0,4,6,5] [] [] t186710 = true := by
  decide +kernel
def t186709 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186709_ok : checkTreeNode 12 85 14 [1,2,0,7,9,12,8,0,4,6,5] [13] [] t186709 = true := by
  decide +kernel
def t186708 : CertTree := (.conflictDup 5 7 7 9)
theorem t186708_ok : checkTreeNode 12 85 14 [1,2,0,7,12,8,9,13,4,6,5] [] [] t186708 = true := by
  decide +kernel
def t186707 : CertTree := (.conflictDup 1 3 8 11)
theorem t186707_ok : checkTreeNode 12 85 14 [1,2,13,7,12,8,9,0,4,6,5] [] [] t186707 = true := by
  decide +kernel
def t186706 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186706_ok : checkTreeNode 12 85 14 [1,2,0,7,12,8,9,0,4,6,5] [13] [] t186706 = true := by
  decide +kernel
def t186705 : CertTree := (.conflictDup 4 6 7 9)
theorem t186705_ok : checkTreeNode 12 85 14 [1,2,0,7,9,8,12,13,4,6,5] [] [] t186705 = true := by
  decide +kernel
def t186704 : CertTree := (.conflictDup 1 3 8 11)
theorem t186704_ok : checkTreeNode 12 85 14 [1,2,13,7,9,8,12,0,4,6,5] [] [] t186704 = true := by
  decide +kernel
def t186703 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186703_ok : checkTreeNode 12 85 14 [1,2,0,7,9,8,12,0,4,6,5] [13] [] t186703 = true := by
  decide +kernel
def t157943 : CertTree := (.conflictDup 4 6 6 8)
theorem t157943_ok : checkTreeNode 12 85 13 [1,2,0,5,10,8,6,12,9,4,7] [] [] t157943 = true := by
  decide +kernel
def t157942 : CertTree := (.conflictDup 0 4 8 11)
theorem t157942_ok : checkTreeNode 12 85 13 [1,2,12,5,10,8,6,0,9,4,7] [] [] t157942 = true := by
  decide +kernel
def t157941 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t157941_ok : checkTreeNode 12 85 13 [1,2,0,5,10,8,6,0,9,4,7] [12] [] t157941 = true := by
  decide +kernel
def t157940 : CertTree := (.branch false t186742 [(2,t186743),(6,t186744)])
theorem t157940_ok : checkTreeNode 12 85 13 [1,2,0,5,9,6,0,10,8,4,7] [] [] t157940 = true := by
  dsimp only [t157940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186742_ok,t186743_ok,t186744_ok]
  decide +kernel
def t157939 : CertTree := (.branch false t186739 [(2,t186740),(7,t186741)])
theorem t157939_ok : checkTreeNode 12 85 13 [1,2,0,5,9,6,10,0,8,4,7] [] [] t157939 = true := by
  dsimp only [t157939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186739_ok,t186740_ok,t186741_ok]
  decide +kernel
def t157938 : CertTree := (.conflictDup 6 8 8 11)
theorem t157938_ok : checkTreeNode 12 85 13 [1,2,0,5,10,6,8,12,9,4,7] [] [] t157938 = true := by
  decide +kernel
def t157937 : CertTree := (.conflictDup 0 4 8 11)
theorem t157937_ok : checkTreeNode 12 85 13 [1,2,12,5,10,6,8,0,9,4,7] [] [] t157937 = true := by
  decide +kernel
def t157936 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t157936_ok : checkTreeNode 12 85 13 [1,2,0,5,10,6,8,0,9,4,7] [12] [] t157936 = true := by
  decide +kernel
def t157935 : CertTree := (.branch false t186736 [(2,t186737),(5,t186738)])
theorem t157935_ok : checkTreeNode 12 85 13 [1,2,0,9,8,0,7,12,4,6,5] [] [] t157935 = true := by
  dsimp only [t157935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186736_ok,t186737_ok,t186738_ok]
  decide +kernel
def t157934 : CertTree := (.branch false t186733 [(2,t186734),(7,t186735)])
theorem t157934_ok : checkTreeNode 12 85 13 [1,2,0,9,8,12,7,0,4,6,5] [] [] t157934 = true := by
  dsimp only [t157934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186733_ok,t186734_ok,t186735_ok]
  decide +kernel
def t157933 : CertTree := (.conflictDup 0 3 8 11)
theorem t157933_ok : checkTreeNode 12 85 13 [1,2,12,9,8,0,7,0,4,6,5] [] [] t157933 = true := by
  decide +kernel
def t157932 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t157932_ok : checkTreeNode 12 85 13 [1,2,0,9,8,0,7,0,4,6,5] [12] [] t157932 = true := by
  decide +kernel
def t157931 : CertTree := (.conflictDup 5 7 7 9)
theorem t157931_ok : checkTreeNode 12 85 13 [1,2,0,8,0,9,7,12,4,6,5] [] [] t157931 = true := by
  decide +kernel
def t157930 : CertTree := (.branch false t186730 [(2,t186731),(7,t186732)])
theorem t157930_ok : checkTreeNode 12 85 13 [1,2,0,8,12,9,7,0,4,6,5] [] [] t157930 = true := by
  dsimp only [t157930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186730_ok,t186731_ok,t186732_ok]
  decide +kernel
def t157929 : CertTree := (.conflictDup 0 3 8 11)
theorem t157929_ok : checkTreeNode 12 85 13 [1,2,12,8,0,9,7,0,4,6,5] [] [] t157929 = true := by
  decide +kernel
def t157928 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157928_ok : checkTreeNode 12 85 13 [1,2,0,8,0,9,7,0,4,6,5] [12] [] t157928 = true := by
  decide +kernel
def t157927 : CertTree := (.branch false t186727 [(2,t186728),(5,t186729)])
theorem t157927_ok : checkTreeNode 12 85 13 [1,2,0,8,9,0,7,12,4,6,5] [] [] t157927 = true := by
  dsimp only [t157927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186727_ok,t186728_ok,t186729_ok]
  decide +kernel
def t157926 : CertTree := (.branch false t186724 [(2,t186725),(7,t186726)])
theorem t157926_ok : checkTreeNode 12 85 13 [1,2,0,8,9,12,7,0,4,6,5] [] [] t157926 = true := by
  dsimp only [t157926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186724_ok,t186725_ok,t186726_ok]
  decide +kernel
def t157925 : CertTree := (.conflictDup 0 3 8 11)
theorem t157925_ok : checkTreeNode 12 85 13 [1,2,12,8,9,0,7,0,4,6,5] [] [] t157925 = true := by
  decide +kernel
def t157924 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t157924_ok : checkTreeNode 12 85 13 [1,2,0,8,9,0,7,0,4,6,5] [12] [] t157924 = true := by
  decide +kernel
def t157923 : CertTree := (.conflictDup 5 7 7 9)
theorem t157923_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,9,12,4,6,5] [] [] t157923 = true := by
  decide +kernel
def t157922 : CertTree := (.branch false t186721 [(2,t186722),(7,t186723)])
theorem t157922_ok : checkTreeNode 12 85 13 [1,2,0,8,12,7,9,0,4,6,5] [] [] t157922 = true := by
  dsimp only [t157922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186721_ok,t186722_ok,t186723_ok]
  decide +kernel
def t157921 : CertTree := (.conflictDup 0 3 8 11)
theorem t157921_ok : checkTreeNode 12 85 13 [1,2,12,8,0,7,9,0,4,6,5] [] [] t157921 = true := by
  decide +kernel
def t157920 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157920_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,9,0,4,6,5] [12] [] t157920 = true := by
  decide +kernel
def t157919 : CertTree := (.conflictDup 4 6 7 9)
theorem t157919_ok : checkTreeNode 12 85 13 [1,2,0,8,9,7,0,12,4,6,5] [] [] t157919 = true := by
  decide +kernel
def t157918 : CertTree := (.branch false t186718 [(2,t186719),(7,t186720)])
theorem t157918_ok : checkTreeNode 12 85 13 [1,2,0,8,9,7,12,0,4,6,5] [] [] t157918 = true := by
  dsimp only [t157918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186718_ok,t186719_ok,t186720_ok]
  decide +kernel
def t157917 : CertTree := (.conflictDup 0 3 8 11)
theorem t157917_ok : checkTreeNode 12 85 13 [1,2,12,8,9,7,0,0,4,6,5] [] [] t157917 = true := by
  decide +kernel
def t157916 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t157916_ok : checkTreeNode 12 85 13 [1,2,0,8,9,7,0,0,4,6,5] [12] [] t157916 = true := by
  decide +kernel
def t157915 : CertTree := (.conflictDup 3 5 7 9)
theorem t157915_ok : checkTreeNode 12 85 13 [1,2,0,9,7,0,8,12,4,6,5] [] [] t157915 = true := by
  decide +kernel
def t157914 : CertTree := (.branch false t186715 [(2,t186716),(7,t186717)])
theorem t157914_ok : checkTreeNode 12 85 13 [1,2,0,9,7,12,8,0,4,6,5] [] [] t157914 = true := by
  dsimp only [t157914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186715_ok,t186716_ok,t186717_ok]
  decide +kernel
def t157913 : CertTree := (.conflictDup 0 3 8 11)
theorem t157913_ok : checkTreeNode 12 85 13 [1,2,12,9,7,0,8,0,4,6,5] [] [] t157913 = true := by
  decide +kernel
def t157912 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t157912_ok : checkTreeNode 12 85 13 [1,2,0,9,7,0,8,0,4,6,5] [12] [] t157912 = true := by
  decide +kernel
def t157911 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t157911_ok : checkTreeNode 12 85 13 [1,2,0,7,0,9,8,12,4,6,5] [] [] t157911 = true := by
  decide +kernel
def t157910 : CertTree := (.branch false t186712 [(2,t186713),(7,t186714)])
theorem t157910_ok : checkTreeNode 12 85 13 [1,2,0,7,12,9,8,0,4,6,5] [] [] t157910 = true := by
  dsimp only [t157910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186712_ok,t186713_ok,t186714_ok]
  decide +kernel
def t157909 : CertTree := (.conflictDup 0 3 8 11)
theorem t157909_ok : checkTreeNode 12 85 13 [1,2,12,7,0,9,8,0,4,6,5] [] [] t157909 = true := by
  decide +kernel
def t157908 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157908_ok : checkTreeNode 12 85 13 [1,2,0,7,0,9,8,0,4,6,5] [12] [] t157908 = true := by
  decide +kernel
def t157907 : CertTree := (.conflictDup 3 5 7 9)
theorem t157907_ok : checkTreeNode 12 85 13 [1,2,0,7,9,0,8,12,4,6,5] [] [] t157907 = true := by
  decide +kernel
def t157906 : CertTree := (.branch false t186709 [(2,t186710),(7,t186711)])
theorem t157906_ok : checkTreeNode 12 85 13 [1,2,0,7,9,12,8,0,4,6,5] [] [] t157906 = true := by
  dsimp only [t157906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186709_ok,t186710_ok,t186711_ok]
  decide +kernel
def t157905 : CertTree := (.conflictDup 0 3 8 11)
theorem t157905_ok : checkTreeNode 12 85 13 [1,2,12,7,9,0,8,0,4,6,5] [] [] t157905 = true := by
  decide +kernel
def t157904 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t157904_ok : checkTreeNode 12 85 13 [1,2,0,7,9,0,8,0,4,6,5] [12] [] t157904 = true := by
  decide +kernel
def t157903 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t157903_ok : checkTreeNode 12 85 13 [1,2,0,7,0,8,9,12,4,6,5] [] [] t157903 = true := by
  decide +kernel
def t157902 : CertTree := (.branch false t186706 [(2,t186707),(7,t186708)])
theorem t157902_ok : checkTreeNode 12 85 13 [1,2,0,7,12,8,9,0,4,6,5] [] [] t157902 = true := by
  dsimp only [t157902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186706_ok,t186707_ok,t186708_ok]
  decide +kernel
def t157901 : CertTree := (.conflictDup 0 3 8 11)
theorem t157901_ok : checkTreeNode 12 85 13 [1,2,12,7,0,8,9,0,4,6,5] [] [] t157901 = true := by
  decide +kernel
def t157900 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157900_ok : checkTreeNode 12 85 13 [1,2,0,7,0,8,9,0,4,6,5] [12] [] t157900 = true := by
  decide +kernel
def t157899 : CertTree := (.conflictDup 3 5 7 9)
theorem t157899_ok : checkTreeNode 12 85 13 [1,2,0,7,9,8,0,12,4,6,5] [] [] t157899 = true := by
  decide +kernel
def t157898 : CertTree := (.branch false t186703 [(2,t186704),(7,t186705)])
theorem t157898_ok : checkTreeNode 12 85 13 [1,2,0,7,9,8,12,0,4,6,5] [] [] t157898 = true := by
  dsimp only [t157898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186703_ok,t186704_ok,t186705_ok]
  decide +kernel
def t157897 : CertTree := (.conflictDup 0 3 8 11)
theorem t157897_ok : checkTreeNode 12 85 13 [1,2,12,7,9,8,0,0,4,6,5] [] [] t157897 = true := by
  decide +kernel
def t157896 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t157896_ok : checkTreeNode 12 85 13 [1,2,0,7,9,8,0,0,4,6,5] [12] [] t157896 = true := by
  decide +kernel
def t118076 : CertTree := (.branch false t157941 [(2,t157942),(7,t157943)])
theorem t118076_ok : checkTreeNode 12 85 12 [1,2,0,5,10,8,6,0,9,4,7] [] [] t118076 = true := by
  dsimp only [t118076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157941_ok,t157942_ok,t157943_ok]
  decide +kernel
def t118075 : CertTree := (.advance 8 10 t157940)
theorem t118075_ok : checkTreeNode 12 85 12 [1,2,0,5,9,6,0,10,8,4,7] [] [] t118075 = true := by
  dsimp only [t118075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157940_ok]
  decide +kernel
def t118074 : CertTree := (.advance 8 10 t157939)
theorem t118074_ok : checkTreeNode 12 85 12 [1,2,0,5,9,6,10,0,8,4,7] [] [] t118074 = true := by
  dsimp only [t118074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157939_ok]
  decide +kernel
def t118073 : CertTree := (.branch false t157936 [(2,t157937),(7,t157938)])
theorem t118073_ok : checkTreeNode 12 85 12 [1,2,0,5,10,6,8,0,9,4,7] [] [] t118073 = true := by
  dsimp only [t118073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157936_ok,t157937_ok,t157938_ok]
  decide +kernel
def t118072 : CertTree := (.branch false t157932 [(2,t157933),(5,t157934),(7,t157935)])
theorem t118072_ok : checkTreeNode 12 85 12 [1,2,0,9,8,0,7,0,4,6,5] [] [] t118072 = true := by
  dsimp only [t118072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157932_ok,t157933_ok,t157934_ok,t157935_ok]
  decide +kernel
def t118071 : CertTree := (.branch false t157928 [(2,t157929),(4,t157930),(7,t157931)])
theorem t118071_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,7,0,4,6,5] [] [] t118071 = true := by
  dsimp only [t118071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157928_ok,t157929_ok,t157930_ok,t157931_ok]
  decide +kernel
def t118070 : CertTree := (.branch false t157924 [(2,t157925),(5,t157926),(7,t157927)])
theorem t118070_ok : checkTreeNode 12 85 12 [1,2,0,8,9,0,7,0,4,6,5] [] [] t118070 = true := by
  dsimp only [t118070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157924_ok,t157925_ok,t157926_ok,t157927_ok]
  decide +kernel
def t118069 : CertTree := (.branch false t157920 [(2,t157921),(4,t157922),(7,t157923)])
theorem t118069_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,9,0,4,6,5] [] [] t118069 = true := by
  dsimp only [t118069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157920_ok,t157921_ok,t157922_ok,t157923_ok]
  decide +kernel
def t118068 : CertTree := (.branch false t157916 [(2,t157917),(6,t157918),(7,t157919)])
theorem t118068_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,0,0,4,6,5] [] [] t118068 = true := by
  dsimp only [t118068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157916_ok,t157917_ok,t157918_ok,t157919_ok]
  decide +kernel
def t118067 : CertTree := (.branch false t157912 [(2,t157913),(5,t157914),(7,t157915)])
theorem t118067_ok : checkTreeNode 12 85 12 [1,2,0,9,7,0,8,0,4,6,5] [] [] t118067 = true := by
  dsimp only [t118067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157912_ok,t157913_ok,t157914_ok,t157915_ok]
  decide +kernel
def t118066 : CertTree := (.branch false t157908 [(2,t157909),(4,t157910),(7,t157911)])
theorem t118066_ok : checkTreeNode 12 85 12 [1,2,0,7,0,9,8,0,4,6,5] [] [] t118066 = true := by
  dsimp only [t118066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157908_ok,t157909_ok,t157910_ok,t157911_ok]
  decide +kernel
def t118065 : CertTree := (.branch false t157904 [(2,t157905),(5,t157906),(7,t157907)])
theorem t118065_ok : checkTreeNode 12 85 12 [1,2,0,7,9,0,8,0,4,6,5] [] [] t118065 = true := by
  dsimp only [t118065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157904_ok,t157905_ok,t157906_ok,t157907_ok]
  decide +kernel
def t118064 : CertTree := (.branch false t157900 [(2,t157901),(4,t157902),(7,t157903)])
theorem t118064_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,9,0,4,6,5] [] [] t118064 = true := by
  dsimp only [t118064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157900_ok,t157901_ok,t157902_ok,t157903_ok]
  decide +kernel
def t118063 : CertTree := (.branch false t157896 [(2,t157897),(6,t157898),(7,t157899)])
theorem t118063_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,0,0,4,6,5] [] [] t118063 = true := by
  dsimp only [t118063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157896_ok,t157897_ok,t157898_ok,t157899_ok]
  decide +kernel
def t80663 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t80663_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,6,10,8,4,7] [] [] t80663 = true := by
  decide +kernel
def t80662 : CertTree := (.conflictDup 4 6 8 11)
theorem t80662_ok : checkTreeNode 12 85 11 [1,2,0,5,10,9,6,0,8,4,7] [] [] t80662 = true := by
  decide +kernel
def t80661 : CertTree := (.conflictDup 1 3 8 10)
theorem t80661_ok : checkTreeNode 12 85 11 [1,2,10,5,0,9,6,0,8,4,7] [] [] t80661 = true := by
  decide +kernel
def t80660 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80660_ok : checkTreeNode 12 85 11 [1,2,0,5,0,9,6,0,8,4,7] [10] [] t80660 = true := by
  decide +kernel
def t80659 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t80659_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,6,10,9,4,7] [] [] t80659 = true := by
  decide +kernel
def t80658 : CertTree := (.advance 9 11 t118076)
theorem t80658_ok : checkTreeNode 12 85 11 [1,2,0,5,10,8,6,0,9,4,7] [] [] t80658 = true := by
  dsimp only [t80658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118076_ok]
  decide +kernel
def t80657 : CertTree := (.conflictDup 0 3 8 10)
theorem t80657_ok : checkTreeNode 12 85 11 [1,2,10,5,0,8,6,0,9,4,7] [] [] t80657 = true := by
  decide +kernel
def t80656 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80656_ok : checkTreeNode 12 85 11 [1,2,0,5,0,8,6,0,9,4,7] [10] [] t80656 = true := by
  decide +kernel
def t80655 : CertTree := (.conflictDup 6 8 8 11)
theorem t80655_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,9,10,8,4,7] [] [] t80655 = true := by
  decide +kernel
def t80654 : CertTree := (.conflictDup 3 5 5 7)
theorem t80654_ok : checkTreeNode 12 85 11 [1,2,0,5,10,6,9,0,8,4,7] [] [] t80654 = true := by
  decide +kernel
def t80653 : CertTree := (.conflictDup 1 3 8 10)
theorem t80653_ok : checkTreeNode 12 85 11 [1,2,10,5,0,6,9,0,8,4,7] [] [] t80653 = true := by
  decide +kernel
def t80652 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80652_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,9,0,8,4,7] [10] [] t80652 = true := by
  decide +kernel
def t80651 : CertTree := (.advance 9 11 t118075)
theorem t80651_ok : checkTreeNode 12 85 11 [1,2,0,5,9,6,0,10,8,4,7] [] [] t80651 = true := by
  dsimp only [t80651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118075_ok]
  decide +kernel
def t80650 : CertTree := (.advance 9 11 t118074)
theorem t80650_ok : checkTreeNode 12 85 11 [1,2,0,5,9,6,10,0,8,4,7] [] [] t80650 = true := by
  dsimp only [t80650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118074_ok]
  decide +kernel
def t80649 : CertTree := (.conflictDup 1 3 8 10)
theorem t80649_ok : checkTreeNode 12 85 11 [1,2,10,5,9,6,0,0,8,4,7] [] [] t80649 = true := by
  decide +kernel
def t80648 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t80648_ok : checkTreeNode 12 85 11 [1,2,0,5,9,6,0,0,8,4,7] [10] [] t80648 = true := by
  decide +kernel
def t80647 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t80647_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,8,10,9,4,7] [] [] t80647 = true := by
  decide +kernel
def t80646 : CertTree := (.advance 9 11 t118073)
theorem t80646_ok : checkTreeNode 12 85 11 [1,2,0,5,10,6,8,0,9,4,7] [] [] t80646 = true := by
  dsimp only [t80646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118073_ok]
  decide +kernel
def t80645 : CertTree := (.conflictDup 0 3 8 10)
theorem t80645_ok : checkTreeNode 12 85 11 [1,2,10,5,0,6,8,0,9,4,7] [] [] t80645 = true := by
  decide +kernel
def t80644 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80644_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,8,0,9,4,7] [10] [] t80644 = true := by
  decide +kernel
def t80643 : CertTree := (.advance 9 11 t118072)
theorem t80643_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,7,0,4,6,5] [] [] t80643 = true := by
  dsimp only [t80643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118072_ok]
  decide +kernel
def t80642 : CertTree := (.advance 9 11 t118071)
theorem t80642_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,7,0,4,6,5] [] [] t80642 = true := by
  dsimp only [t80642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118071_ok]
  decide +kernel
def t80641 : CertTree := (.advance 9 11 t118070)
theorem t80641_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,7,0,4,6,5] [] [] t80641 = true := by
  dsimp only [t80641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118070_ok]
  decide +kernel
def t80640 : CertTree := (.advance 9 11 t118069)
theorem t80640_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,9,0,4,6,5] [] [] t80640 = true := by
  dsimp only [t80640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118069_ok]
  decide +kernel
def t80639 : CertTree := (.advance 9 11 t118068)
theorem t80639_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,0,0,4,6,5] [] [] t80639 = true := by
  dsimp only [t80639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118068_ok]
  decide +kernel
def t80638 : CertTree := (.advance 9 11 t118067)
theorem t80638_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,8,0,4,6,5] [] [] t80638 = true := by
  dsimp only [t80638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118067_ok]
  decide +kernel
def t80637 : CertTree := (.advance 9 11 t118066)
theorem t80637_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,8,0,4,6,5] [] [] t80637 = true := by
  dsimp only [t80637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118066_ok]
  decide +kernel
def t80636 : CertTree := (.advance 9 11 t118065)
theorem t80636_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,8,0,4,6,5] [] [] t80636 = true := by
  dsimp only [t80636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118065_ok]
  decide +kernel
def t80635 : CertTree := (.advance 9 11 t118064)
theorem t80635_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,9,0,4,6,5] [] [] t80635 = true := by
  dsimp only [t80635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118064_ok]
  decide +kernel
def t80634 : CertTree := (.advance 9 11 t118063)
theorem t80634_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,0,0,4,6,5] [] [] t80634 = true := by
  dsimp only [t80634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118063_ok]
  decide +kernel
def t44857 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44857_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,6,9,8,4,7] [] [] t44857 = true := by
  decide +kernel
def t44856 : CertTree := (.branch false t80660 [(2,t80661),(4,t80662),(7,t80663)])
theorem t44856_ok : checkTreeNode 12 85 10 [1,2,0,5,0,9,6,0,8,4,7] [] [] t44856 = true := by
  dsimp only [t44856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80660_ok,t80661_ok,t80662_ok,t80663_ok]
  decide +kernel
def t44855 : CertTree := (.dual 9 [(1,p 0x2e520e4c731439882c518828c2)] [])
theorem t44855_ok : checkTreeNode 12 85 10 [1,2,0,5,9,0,6,0,8,4,7] [] [] t44855 = true := by
  decide +kernel
def t44854 : CertTree := (.conflictDup 1 3 9 11)
theorem t44854_ok : checkTreeNode 12 85 10 [1,2,9,5,0,0,6,0,8,4,7] [] [] t44854 = true := by
  decide +kernel
def t44853 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44853_ok : checkTreeNode 12 85 10 [1,2,0,5,0,0,6,0,8,4,7] [9] [] t44853 = true := by
  decide +kernel
def t44852 : CertTree := (.branch false t80656 [(2,t80657),(4,t80658),(7,t80659)])
theorem t44852_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,6,0,9,4,7] [] [] t44852 = true := by
  dsimp only [t44852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80656_ok,t80657_ok,t80658_ok,t80659_ok]
  decide +kernel
def t44851 : CertTree := (.dual 10003 [(385,p 0x5cb4a05a4e292622414834618830c2),(128,p 0x5cb4a0524e25261e394824418820c2),(769,p 0x2e525025271e314824418820c2)] [])
theorem t44851_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,6,9,0,4,7] [] [] t44851 = true := by
  decide +kernel
def t44850 : CertTree := (.conflictDup 3 5 5 7)
theorem t44850_ok : checkTreeNode 12 85 10 [1,2,0,5,9,8,6,0,0,4,7] [] [] t44850 = true := by
  decide +kernel
def t44849 : CertTree := (.conflictDup 1 3 9 11)
theorem t44849_ok : checkTreeNode 12 85 10 [1,2,9,5,0,8,6,0,0,4,7] [] [] t44849 = true := by
  decide +kernel
def t44848 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t44848_ok : checkTreeNode 12 85 10 [1,2,0,5,0,8,6,0,0,4,7] [9] [] t44848 = true := by
  decide +kernel
def t44847 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t44847_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,0,9,8,4,7] [] [] t44847 = true := by
  decide +kernel
def t44846 : CertTree := (.branch false t80652 [(2,t80653),(4,t80654),(7,t80655)])
theorem t44846_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,9,0,8,4,7] [] [] t44846 = true := by
  dsimp only [t44846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80652_ok,t80653_ok,t80654_ok,t80655_ok]
  decide +kernel
def t44845 : CertTree := (.branch false t80648 [(2,t80649),(6,t80650),(7,t80651)])
theorem t44845_ok : checkTreeNode 12 85 10 [1,2,0,5,9,6,0,0,8,4,7] [] [] t44845 = true := by
  dsimp only [t44845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80648_ok,t80649_ok,t80650_ok,t80651_ok]
  decide +kernel
def t44844 : CertTree := (.conflictDup 1 3 9 11)
theorem t44844_ok : checkTreeNode 12 85 10 [1,2,9,5,0,6,0,0,8,4,7] [] [] t44844 = true := by
  decide +kernel
def t44843 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t44843_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,0,0,8,4,7] [9] [] t44843 = true := by
  decide +kernel
def t44842 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t44842_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,0,8,9,4,7] [] [] t44842 = true := by
  decide +kernel
def t44841 : CertTree := (.dual 10003 [(385,p 0x5cb4a05a4e292622414834618830c2),(128,p 0x5cb4a0524e25261e394824418820c2),(769,p 0x2e525025271e314824418820c2)] [])
theorem t44841_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,9,8,0,4,7] [] [] t44841 = true := by
  decide +kernel
def t44840 : CertTree := (.dual 10003 [(556,p 0x5cb4a0b94730839441c834618830c2),(555,p 0x2e5a5044839839ca24418820c2)] [])
theorem t44840_ok : checkTreeNode 12 85 10 [1,2,0,5,9,6,0,8,0,4,7] [] [] t44840 = true := by
  decide +kernel
def t44839 : CertTree := (.conflictDup 1 3 9 11)
theorem t44839_ok : checkTreeNode 12 85 10 [1,2,9,5,0,6,0,8,0,4,7] [] [] t44839 = true := by
  decide +kernel
def t44838 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t44838_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,0,8,0,4,7] [9] [] t44838 = true := by
  decide +kernel
def t44837 : CertTree := (.branch false t80644 [(2,t80645),(4,t80646),(7,t80647)])
theorem t44837_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,8,0,9,4,7] [] [] t44837 = true := by
  dsimp only [t44837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80644_ok,t80645_ok,t80646_ok,t80647_ok]
  decide +kernel
def t44836 : CertTree := (.dual 10003 [(385,p 0x5cb4a05a4e292622414834618830c2),(128,p 0x5cb4a0524e25261e394824418820c2),(769,p 0x2e525025271e314824418820c2)] [])
theorem t44836_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,8,9,0,4,7] [] [] t44836 = true := by
  decide +kernel
def t44835 : CertTree := (.conflictDup 3 5 5 7)
theorem t44835_ok : checkTreeNode 12 85 10 [1,2,0,5,9,6,8,0,0,4,7] [] [] t44835 = true := by
  decide +kernel
def t44834 : CertTree := (.conflictDup 1 3 9 11)
theorem t44834_ok : checkTreeNode 12 85 10 [1,2,9,5,0,6,8,0,0,4,7] [] [] t44834 = true := by
  decide +kernel
def t44833 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t44833_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,8,0,0,4,7] [9] [] t44833 = true := by
  decide +kernel
def t44832 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44832_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,7,9,4,6,5] [] [] t44832 = true := by
  decide +kernel
def t44831 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t44831_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,7,0,4,6,5] [] [] t44831 = true := by
  decide +kernel
def t44830 : CertTree := (.advance 8 10 t80643)
theorem t44830_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,7,0,4,6,5] [] [] t44830 = true := by
  dsimp only [t44830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80643_ok]
  decide +kernel
def t44829 : CertTree := (.conflictDup 1 3 9 11)
theorem t44829_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,7,0,4,6,5] [] [] t44829 = true := by
  decide +kernel
def t44828 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44828_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,7,0,4,6,5] [9] [] t44828 = true := by
  decide +kernel
def t44827 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44827_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,7,9,4,6,5] [] [] t44827 = true := by
  decide +kernel
def t44826 : CertTree := (.advance 8 10 t80642)
theorem t44826_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,7,0,4,6,5] [] [] t44826 = true := by
  dsimp only [t44826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80642_ok]
  decide +kernel
def t44825 : CertTree := (.advance 8 10 t80641)
theorem t44825_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,7,0,4,6,5] [] [] t44825 = true := by
  dsimp only [t44825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80641_ok]
  decide +kernel
def t44824 : CertTree := (.conflictDup 1 3 9 11)
theorem t44824_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,7,0,4,6,5] [] [] t44824 = true := by
  decide +kernel
def t44823 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44823_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,7,0,4,6,5] [9] [] t44823 = true := by
  decide +kernel
def t44822 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t44822_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,9,4,6,5] [] [] t44822 = true := by
  decide +kernel
def t44821 : CertTree := (.advance 8 10 t80640)
theorem t44821_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,9,0,4,6,5] [] [] t44821 = true := by
  dsimp only [t44821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80640_ok]
  decide +kernel
def t44820 : CertTree := (.advance 8 10 t80639)
theorem t44820_ok : checkTreeNode 12 85 10 [1,2,0,8,9,7,0,0,4,6,5] [] [] t44820 = true := by
  dsimp only [t44820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80639_ok]
  decide +kernel
def t44819 : CertTree := (.conflictDup 1 3 9 11)
theorem t44819_ok : checkTreeNode 12 85 10 [1,2,9,8,0,7,0,0,4,6,5] [] [] t44819 = true := by
  decide +kernel
def t44818 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t44818_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,0,4,6,5] [9] [] t44818 = true := by
  decide +kernel
def t44817 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44817_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,9,4,6,5] [] [] t44817 = true := by
  decide +kernel
def t44816 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t44816_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,8,0,4,6,5] [] [] t44816 = true := by
  decide +kernel
def t44815 : CertTree := (.advance 8 10 t80638)
theorem t44815_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,8,0,4,6,5] [] [] t44815 = true := by
  dsimp only [t44815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80638_ok]
  decide +kernel
def t44814 : CertTree := (.conflictDup 1 3 9 11)
theorem t44814_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,8,0,4,6,5] [] [] t44814 = true := by
  decide +kernel
def t44813 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44813_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,0,4,6,5] [9] [] t44813 = true := by
  decide +kernel
def t44812 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44812_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,8,9,4,6,5] [] [] t44812 = true := by
  decide +kernel
def t44811 : CertTree := (.advance 8 10 t80637)
theorem t44811_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,8,0,4,6,5] [] [] t44811 = true := by
  dsimp only [t44811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80637_ok]
  decide +kernel
def t44810 : CertTree := (.advance 8 10 t80636)
theorem t44810_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,8,0,4,6,5] [] [] t44810 = true := by
  dsimp only [t44810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80636_ok]
  decide +kernel
def t44809 : CertTree := (.conflictDup 1 3 9 11)
theorem t44809_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,8,0,4,6,5] [] [] t44809 = true := by
  decide +kernel
def t44808 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t44808_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,8,0,4,6,5] [9] [] t44808 = true := by
  decide +kernel
def t44807 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t44807_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,9,4,6,5] [] [] t44807 = true := by
  decide +kernel
def t44806 : CertTree := (.advance 8 10 t80635)
theorem t44806_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,9,0,4,6,5] [] [] t44806 = true := by
  dsimp only [t44806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80635_ok]
  decide +kernel
def t44805 : CertTree := (.advance 8 10 t80634)
theorem t44805_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,0,0,4,6,5] [] [] t44805 = true := by
  dsimp only [t44805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80634_ok]
  decide +kernel
def t44804 : CertTree := (.conflictDup 1 3 9 11)
theorem t44804_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,0,0,4,6,5] [] [] t44804 = true := by
  decide +kernel
def t44803 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t44803_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,0,4,6,5] [9] [] t44803 = true := by
  decide +kernel
def t22760 : CertTree := (.branch false t44853 [(2,t44854),(4,t44855),(5,t44856),(7,t44857)])
theorem t22760_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,6,0,8,4,7] [] [] t22760 = true := by
  dsimp only [t22760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44853_ok,t44854_ok,t44855_ok,t44856_ok,t44857_ok]
  decide +kernel
def t22759 : CertTree := (.dual 10000 [(667,p 0xb96940a49c9a239482c518828c2),(666,p 0xb94940949c89e314824418820c2)] [])
theorem t22759_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,6,8,0,4,7] [] [] t22759 = true := by
  decide +kernel
def t22758 : CertTree := (.branch false t44848 [(2,t44849),(4,t44850),(7,t44851),(8,t44852)])
theorem t22758_ok : checkTreeNode 12 85 9 [1,2,0,5,0,8,6,0,0,4,7] [] [] t22758 = true := by
  dsimp only [t22758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44848_ok,t44849_ok,t44850_ok,t44851_ok,t44852_ok]
  decide +kernel
def t22757 : CertTree := (.dual 10003 [(526,p 0xbae5a0e4c8314398834518828c2),(527,p 0xbae520e44731439882c518828c2),(526,p 0x94a4318c)] [])
theorem t22757_ok : checkTreeNode 12 85 9 [1,2,0,5,8,0,6,0,0,4,7] [] [] t22757 = true := by
  decide +kernel
def t22756 : CertTree := (.conflictDup 0 3 9 11)
theorem t22756_ok : checkTreeNode 12 85 9 [1,2,8,5,0,0,6,0,0,4,7] [] [] t22756 = true := by
  decide +kernel
def t22755 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t22755_ok : checkTreeNode 12 85 9 [1,2,0,5,0,0,6,0,0,4,7] [8] [] t22755 = true := by
  decide +kernel
def t22754 : CertTree := (.branch false t44843 [(2,t44844),(4,t44845),(6,t44846),(7,t44847)])
theorem t22754_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,0,0,8,4,7] [] [] t22754 = true := by
  dsimp only [t22754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44843_ok,t44844_ok,t44845_ok,t44846_ok,t44847_ok]
  decide +kernel
def t22753 : CertTree := (.branch false t44838 [(2,t44839),(4,t44840),(6,t44841),(8,t44842)])
theorem t22753_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,0,8,0,4,7] [] [] t22753 = true := by
  dsimp only [t22753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44838_ok,t44839_ok,t44840_ok,t44841_ok,t44842_ok]
  decide +kernel
def t22752 : CertTree := (.branch false t44833 [(2,t44834),(4,t44835),(7,t44836),(8,t44837)])
theorem t22752_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,8,0,0,4,7] [] [] t22752 = true := by
  dsimp only [t22752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44833_ok,t44834_ok,t44835_ok,t44836_ok,t44837_ok]
  decide +kernel
def t22751 : CertTree := (.dual 9997 [(208,p 0xbaeb94730839441c834618830c2),(625,p 0xbaea92730839439c834618830c2),(1042,p 0xaa239ce)] [])
theorem t22751_ok : checkTreeNode 12 85 9 [1,2,0,5,8,6,0,0,0,4,7] [] [] t22751 = true := by
  decide +kernel
def t22750 : CertTree := (.conflictDup 0 3 9 11)
theorem t22750_ok : checkTreeNode 12 85 9 [1,2,8,5,0,6,0,0,0,4,7] [] [] t22750 = true := by
  decide +kernel
def t22749 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t22749_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,0,0,0,4,7] [8] [] t22749 = true := by
  decide +kernel
def t22748 : CertTree := (.conflictDup 6 8 8 11)
theorem t22748_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,8,4,6,5] [] [] t22748 = true := by
  decide +kernel
def t22747 : CertTree := (.conflictDup 5 7 8 11)
theorem t22747_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,7,0,4,6,5] [] [] t22747 = true := by
  decide +kernel
def t22746 : CertTree := (.branch false t44828 [(2,t44829),(3,t44830),(5,t44831),(7,t44832)])
theorem t22746_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,7,0,4,6,5] [] [] t22746 = true := by
  dsimp only [t22746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44828_ok,t44829_ok,t44830_ok,t44831_ok,t44832_ok]
  decide +kernel
def t22745 : CertTree := (.branch false t44823 [(2,t44824),(4,t44825),(5,t44826),(7,t44827)])
theorem t22745_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,7,0,4,6,5] [] [] t22745 = true := by
  dsimp only [t22745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44823_ok,t44824_ok,t44825_ok,t44826_ok,t44827_ok]
  decide +kernel
def t22744 : CertTree := (.conflictDup 0 3 9 11)
theorem t22744_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,7,0,4,6,5] [] [] t22744 = true := by
  decide +kernel
def t22743 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t22743_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,0,4,6,5] [8] [] t22743 = true := by
  decide +kernel
def t22742 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34d1c318818c2)] [])
theorem t22742_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,8,4,6,5] [] [] t22742 = true := by
  decide +kernel
def t22741 : CertTree := (.conflictDup 5 7 8 11)
theorem t22741_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,8,0,4,6,5] [] [] t22741 = true := by
  decide +kernel
def t22740 : CertTree := (.conflictDup 4 6 8 11)
theorem t22740_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,0,0,4,6,5] [] [] t22740 = true := by
  decide +kernel
def t22739 : CertTree := (.branch false t44818 [(2,t44819),(4,t44820),(6,t44821),(7,t44822)])
theorem t22739_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,0,0,4,6,5] [] [] t22739 = true := by
  dsimp only [t22739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44818_ok,t44819_ok,t44820_ok,t44821_ok,t44822_ok]
  decide +kernel
def t22738 : CertTree := (.conflictDup 0 3 9 11)
theorem t22738_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,0,0,4,6,5] [] [] t22738 = true := by
  decide +kernel
def t22737 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t22737_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,0,4,6,5] [8] [] t22737 = true := by
  decide +kernel
def t22736 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t22736_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,8,4,6,5] [] [] t22736 = true := by
  decide +kernel
def t22735 : CertTree := (.branch false t44813 [(2,t44814),(3,t44815),(5,t44816),(7,t44817)])
theorem t22735_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,8,0,4,6,5] [] [] t22735 = true := by
  dsimp only [t22735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44813_ok,t44814_ok,t44815_ok,t44816_ok,t44817_ok]
  decide +kernel
def t22734 : CertTree := (.conflictDup 4 6 8 11)
theorem t22734_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,0,0,4,6,5] [] [] t22734 = true := by
  decide +kernel
def t22733 : CertTree := (.conflictDup 3 5 8 11)
theorem t22733_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,0,0,4,6,5] [] [] t22733 = true := by
  decide +kernel
def t22732 : CertTree := (.conflictDup 0 3 9 11)
theorem t22732_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,0,0,4,6,5] [] [] t22732 = true := by
  decide +kernel
def t22731 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t22731_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,0,4,6,5] [8] [] t22731 = true := by
  decide +kernel
def t22730 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t22730_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,8,4,6,5] [] [] t22730 = true := by
  decide +kernel
def t22729 : CertTree := (.branch false t44808 [(2,t44809),(4,t44810),(5,t44811),(7,t44812)])
theorem t22729_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,8,0,4,6,5] [] [] t22729 = true := by
  dsimp only [t22729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44808_ok,t44809_ok,t44810_ok,t44811_ok,t44812_ok]
  decide +kernel
def t22728 : CertTree := (.branch false t44803 [(2,t44804),(4,t44805),(6,t44806),(7,t44807)])
theorem t22728_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,0,0,4,6,5] [] [] t22728 = true := by
  dsimp only [t22728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44803_ok,t44804_ok,t44805_ok,t44806_ok,t44807_ok]
  decide +kernel
def t22727 : CertTree := (.conflictDup 3 5 8 11)
theorem t22727_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,0,0,4,6,5] [] [] t22727 = true := by
  decide +kernel
def t22726 : CertTree := (.conflictDup 0 3 9 11)
theorem t22726_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,0,0,4,6,5] [] [] t22726 = true := by
  decide +kernel
def t22725 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t22725_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,0,4,6,5] [8] [] t22725 = true := by
  decide +kernel
def t11000 : CertTree := (.branch false t22755 [(2,t22756),(4,t22757),(5,t22758),(7,t22759),(8,t22760)])
theorem t11000_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,6,0,0,4,7] [] [] t11000 = true := by
  dsimp only [t11000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22755_ok,t22756_ok,t22757_ok,t22758_ok,t22759_ok,t22760_ok]
  decide +kernel
def t10999 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t10999_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,6,0,7,4,0] [] [] t10999 = true := by
  decide +kernel
def t10998 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96940a49c8a231482c518828c2),(417,p 0x5cb5a8b96940a49c8a2314824418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t10998_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,6,7,0,4,0] [] [] t10998 = true := by
  decide +kernel
def t10997 : CertTree := (.dual 6 [(1,p 0x5cb5a8baa4a0e21061e394824418820c2)] [])
theorem t10997_ok : checkTreeNode 12 85 8 [1,2,0,5,0,7,6,0,0,4,0] [] [] t10997 = true := by
  decide +kernel
def t10996 : CertTree := (.dual 8 [(1,p 0x5cb5a8bae520e44731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t10996_ok : checkTreeNode 12 85 8 [1,2,0,5,7,0,6,0,0,4,0] [] [] t10996 = true := by
  decide +kernel
def t10995 : CertTree := (.dual 48 [(2,p 0x5cb5a8bae5a0e4d11ca40c51852882942),(1,p 0x172d6a2eb9283913c62902946),(2,p 0xb96b5175c841c89e3148),(3,p 0xb96b51744841c79a2948),(1,p 0x2e5ad421081a294a),(15,p 0x5ad6)] [])
theorem t10995_ok : checkTreeNode 12 85 8 [1,2,7,5,0,0,6,0,0,4,0] [] [] t10995 = true := by
  decide +kernel
def t10994 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c9a2394834518828c2),(1,p 0xb96b5175c941c89e31482c418820c2),(2,p 0xb96b5175c841c89e314824418820c2),(3,p 0xb96b51744841c79a29481c318818c2),(1,p 0x2e5ad421081a294a),(15,p 0x5ad6)] [])
theorem t10994_ok : checkTreeNode 12 85 8 [1,2,0,5,0,0,6,0,0,4,0] [7] [] t10994 = true := by
  decide +kernel
def t10993 : CertTree := (.branch false t22749 [(2,t22750),(4,t22751),(6,t22752),(7,t22753),(8,t22754)])
theorem t10993_ok : checkTreeNode 12 85 8 [1,2,0,5,0,6,0,0,0,4,7] [] [] t10993 = true := by
  dsimp only [t10993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22749_ok,t22750_ok,t22751_ok,t22752_ok,t22753_ok,t22754_ok]
  decide +kernel
def t10992 : CertTree := (.dual 9999 [(217,p 0x5cb5a85ad25d728e622394834618830c2),(218,p 0x5cb5a85ad25d524e622394834518828c2),(435,p 0x5cb5a85ad25d320e61e394824418820c2),(434,p 0x5cb5a85ad255120e61e314824418820c2)] [])
theorem t10992_ok : checkTreeNode 12 85 8 [1,2,0,5,0,6,0,0,7,4,0] [] [] t10992 = true := by
  decide +kernel
def t10991 : CertTree := (.dual 16 [(1,p 0x5cb5a8b96941724e622394834518828c2),(1,p 0x5cb5a8b96941120e61e314824418820c2)] [])
theorem t10991_ok : checkTreeNode 12 85 8 [1,2,0,5,0,6,0,7,0,4,0] [] [] t10991 = true := by
  decide +kernel
def t10990 : CertTree := (.dual 6 [(1,p 0x5cb5a8baa4a0e21061e394824418820c2)] [])
theorem t10990_ok : checkTreeNode 12 85 8 [1,2,0,5,0,6,7,0,0,4,0] [] [] t10990 = true := by
  decide +kernel
def t10989 : CertTree := (.dual 10002 [(161,p 0x5cb5a8baeb92730839439c834618830c2),(645,p 0x5cb5a8baeb92730839439c834518828c2),(162,p 0x5cb5a8bae990730739439c834518828c2),(806,p 0xb5ac4a52)] [])
theorem t10989_ok : checkTreeNode 12 85 8 [1,2,0,5,7,6,0,0,0,4,0] [] [] t10989 = true := by
  decide +kernel
def t10988 : CertTree := (.dual 48 [(2,p 0x5cb5a8baeb9273111ca40c51852882942),(1,p 0x172d6a2eba641cc3c62902946),(2,p 0xb96b5175d120e61e3148),(3,p 0xb96b5174511ce61a2948),(1,p 0x2e5ad444739c294a),(15,p 0x5ad6)] [])
theorem t10988_ok : checkTreeNode 12 85 8 [1,2,7,5,0,6,0,0,0,4,0] [] [] t10988 = true := by
  decide +kernel
def t10987 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e622394834518828c2),(1,p 0xb96b5175d320e61e31482c418820c2),(2,p 0xb96b5175d120e61e314824418820c2),(3,p 0xb96b5174511ce61a29481c318818c2),(1,p 0x2e5ad444739c294a),(15,p 0x5ad6)] [])
theorem t10987_ok : checkTreeNode 12 85 8 [1,2,0,5,0,6,0,0,0,4,0] [7] [] t10987 = true := by
  decide +kernel
def t10986 : CertTree := (.conflictDup 7 9 9 11)
theorem t10986_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,7,4,6,5] [] [] t10986 = true := by
  decide +kernel
def t10985 : CertTree := (.branch false t22743 [(2,t22744),(3,t22745),(4,t22746),(5,t22747),(7,t22748)])
theorem t10985_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,7,0,4,6,5] [] [] t10985 = true := by
  dsimp only [t10985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22743_ok,t22744_ok,t22745_ok,t22746_ok,t22747_ok,t22748_ok]
  decide +kernel
def t10984 : CertTree := (.branch false t22737 [(2,t22738),(3,t22739),(4,t22740),(6,t22741),(7,t22742)])
theorem t10984_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,0,0,4,6,5] [] [] t10984 = true := by
  dsimp only [t10984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22737_ok,t22738_ok,t22739_ok,t22740_ok,t22741_ok,t22742_ok]
  decide +kernel
def t10983 : CertTree := (.branch false t22731 [(2,t22732),(3,t22733),(5,t22734),(6,t22735),(7,t22736)])
theorem t10983_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,0,0,4,6,5] [] [] t10983 = true := by
  dsimp only [t10983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22731_ok,t22732_ok,t22733_ok,t22734_ok,t22735_ok,t22736_ok]
  decide +kernel
def t10982 : CertTree := (.branch false t22725 [(2,t22726),(4,t22727),(5,t22728),(6,t22729),(7,t22730)])
theorem t10982_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,0,0,4,6,5] [] [] t10982 = true := by
  dsimp only [t10982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22725_ok,t22726_ok,t22727_ok,t22728_ok,t22729_ok,t22730_ok]
  decide +kernel
def t10981 : CertTree := (.conflictDup 0 3 8 10)
theorem t10981_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,0,0,4,6,5] [] [] t10981 = true := by
  decide +kernel
def t10980 : CertTree := (.dual 48 [(2,p 0x175d344f34518828c2),(1,p 0x174d13cd2c418820c2),(2,p 0x174513cd24418820c2),(3,p 0x1144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t10980_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,0,4,6,5] [7] [] t10980 = true := by
  decide +kernel
def t4497 : CertTree := (.dual 16 [(1,p 0xb96b5172d282a9a239482c518828c2),(1,p 0xb96b5172d282689e31482c418820c2),(1,p 0xb5ac318c)] [])
theorem t4497_ok : checkTreeNode 12 85 7 [1,2,0,5,0,0,0,6,0,4,0] [] [] t4497 = true := by
  decide +kernel
def t4496 : CertTree := (.branch false t10994 [(2,t10995),(4,t10996),(5,t10997),(7,t10998),(8,t10999),(10,t11000)])
theorem t4496_ok : checkTreeNode 12 85 7 [1,2,0,5,0,0,6,0,0,4,0] [] [] t4496 = true := by
  dsimp only [t4496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10994_ok,t10995_ok,t10996_ok,t10997_ok,t10998_ok,t10999_ok,t11000_ok]
  decide +kernel
def t4495 : CertTree := (.branch false t10987 [(2,t10988),(4,t10989),(6,t10990),(7,t10991),(8,t10992),(10,t10993)])
theorem t4495_ok : checkTreeNode 12 85 7 [1,2,0,5,0,6,0,0,0,4,0] [] [] t4495 = true := by
  dsimp only [t4495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10987_ok,t10988_ok,t10989_ok,t10990_ok,t10991_ok,t10992_ok,t10993_ok]
  decide +kernel
def t4494 : CertTree := (.dual 10000 [(556,p 0xb96b5175d544831439882c518828c2),(555,p 0xb96b5175d544731439882c518828c2),(556,p 0x5cb5a8aa279a318a),(555,p 0xb5ac318c)] [])
theorem t4494_ok : checkTreeNode 12 85 7 [1,2,0,5,6,0,0,0,0,4,0] [] [] t4494 = true := by
  decide +kernel
def t4493 : CertTree := (.dual 48 [(2,p 0xb96b5175d74d11ca40c51852882942),(1,p 0x2e5ad45d74d13c62902946),(2,p 0x172d6a2eba289e3148),(3,p 0x172d6a2e8a279a2948),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t4493_ok : checkTreeNode 12 85 7 [1,2,6,5,0,0,0,0,0,4,0] [] [] t4493 = true := by
  decide +kernel
def t4492 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae9a2394834518828c2),(1,p 0x172d6a2eba689e31482c418820c2),(2,p 0x172d6a2eba289e314824418820c2),(3,p 0x172d6a2e8a279a29481c318818c2),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t4492_ok : checkTreeNode 12 85 7 [1,2,0,5,0,0,0,0,0,4,0] [6] [] t4492 = true := by
  decide +kernel
def t4491 : CertTree := (.branch false t10980 [(2,t10981),(3,t10982),(4,t10983),(5,t10984),(6,t10985),(7,t10986)])
theorem t4491_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,0,4,6,5] [] [] t4491 = true := by
  dsimp only [t4491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10980_ok,t10981_ok,t10982_ok,t10983_ok,t10984_ok,t10985_ok,t10986_ok]
  decide +kernel
end Pure12L85
