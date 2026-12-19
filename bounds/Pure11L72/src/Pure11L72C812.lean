import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227528 : CertTree := (.conflictDup 0 3 7 10)
theorem t227528_ok : checkTreeNode 11 72 16 [2,1,15,5,7,9,11,8,6,4] [13] [] t227528 = true := by
  decide +kernel
def t227527 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227527_ok : checkTreeNode 11 72 16 [2,1,0,5,7,9,11,8,6,4] [15,13] [] t227527 = true := by
  decide +kernel
def t223963 : CertTree := (.conflictDup 0 4 7 10)
theorem t223963_ok : checkTreeNode 11 72 15 [2,1,14,5,8,7,9,12,6,4] [11] [] t223963 = true := by
  decide +kernel
def t223962 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223962_ok : checkTreeNode 11 72 15 [2,1,0,5,8,7,9,12,6,4] [14,11] [] t223962 = true := by
  decide +kernel
def t223961 : CertTree := (.branch false t227527 [(2,t227528)])
theorem t223961_ok : checkTreeNode 11 72 15 [2,1,0,5,7,9,11,8,6,4] [13] [] t223961 = true := by
  dsimp only [t223961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227527_ok,t227528_ok]
  decide +kernel
def t215540 : CertTree := (.conflictDup 2 4 7 9)
theorem t215540_ok : checkTreeNode 11 72 14 [2,1,13,5,9,7,8,12,6,4] [11] [] t215540 = true := by
  decide +kernel
def t215539 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215539_ok : checkTreeNode 11 72 14 [2,1,0,5,9,7,8,12,6,4] [13,11] [] t215539 = true := by
  decide +kernel
def t215538 : CertTree := (.branch false t223962 [(2,t223963)])
theorem t215538_ok : checkTreeNode 11 72 14 [2,1,0,5,8,7,9,12,6,4] [11] [] t215538 = true := by
  dsimp only [t215538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223962_ok,t223963_ok]
  decide +kernel
def t215537 : CertTree := (.conflictDup 2 4 7 10)
theorem t215537_ok : checkTreeNode 11 72 14 [2,1,13,5,7,9,11,8,6,4] [] [] t215537 = true := by
  decide +kernel
def t215536 : CertTree := (.advance 7 9 t223961)
theorem t215536_ok : checkTreeNode 11 72 14 [2,1,0,5,7,9,11,8,6,4] [13] [] t215536 = true := by
  dsimp only [t215536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223961_ok]
  decide +kernel
def t198435 : CertTree := (.branch false t215539 [(2,t215540)])
theorem t198435_ok : checkTreeNode 11 72 13 [2,1,0,5,9,7,8,12,6,4] [11] [] t198435 = true := by
  dsimp only [t198435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215539_ok,t215540_ok]
  decide +kernel
def t198434 : CertTree := (.conflictDup 0 3 5 7)
theorem t198434_ok : checkTreeNode 11 72 13 [2,1,12,5,9,7,8,0,6,4] [11] [] t198434 = true := by
  decide +kernel
def t198433 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198433_ok : checkTreeNode 11 72 13 [2,1,0,5,9,7,8,0,6,4] [12,11] [] t198433 = true := by
  decide +kernel
def t198432 : CertTree := (.advance 3 5 t215538)
theorem t198432_ok : checkTreeNode 11 72 13 [2,1,0,5,8,7,9,12,6,4] [11] [] t198432 = true := by
  dsimp only [t198432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215538_ok]
  decide +kernel
def t198431 : CertTree := (.conflictDup 0 3 4 6)
theorem t198431_ok : checkTreeNode 11 72 13 [2,1,12,5,8,7,9,0,6,4] [11] [] t198431 = true := by
  decide +kernel
def t198430 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198430_ok : checkTreeNode 11 72 13 [2,1,0,5,8,7,9,0,6,4] [12,11] [] t198430 = true := by
  decide +kernel
def t198429 : CertTree := (.branch false t215536 [(2,t215537)])
theorem t198429_ok : checkTreeNode 11 72 13 [2,1,0,5,7,9,11,8,6,4] [] [] t198429 = true := by
  dsimp only [t198429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215536_ok,t215537_ok]
  decide +kernel
def t170906 : CertTree := (.conflictDup 3 6 6 10)
theorem t170906_ok : checkTreeNode 11 72 12 [2,1,0,5,9,11,8,7,6,4] [] [] t170906 = true := by
  decide +kernel
def t170905 : CertTree := (.conflictDup 1 4 7 10)
theorem t170905_ok : checkTreeNode 11 72 12 [2,1,11,5,9,0,8,7,6,4] [] [] t170905 = true := by
  decide +kernel
def t170904 : CertTree := (.dual 6 [(1,p 0x1e318a24418820c2)] [])
theorem t170904_ok : checkTreeNode 11 72 12 [2,1,0,5,9,0,8,7,6,4] [11] [] t170904 = true := by
  decide +kernel
def t170903 : CertTree := (.conflictDup 3 6 6 10)
theorem t170903_ok : checkTreeNode 11 72 12 [2,1,0,5,11,9,7,8,6,4] [] [] t170903 = true := by
  decide +kernel
def t170902 : CertTree := (.conflictDup 0 3 7 9)
theorem t170902_ok : checkTreeNode 11 72 12 [2,1,11,5,0,9,7,8,6,4] [] [] t170902 = true := by
  decide +kernel
def t170901 : CertTree := (.dual 6 [(1,p 0x1a294824418820c2)] [])
theorem t170901_ok : checkTreeNode 11 72 12 [2,1,0,5,0,9,7,8,6,4] [11] [] t170901 = true := by
  decide +kernel
def t170900 : CertTree := (.conflictDup 4 6 7 9)
theorem t170900_ok : checkTreeNode 11 72 12 [2,1,0,5,9,8,7,11,6,4] [] [] t170900 = true := by
  decide +kernel
def t170899 : CertTree := (.conflictDup 1 4 4 6)
theorem t170899_ok : checkTreeNode 11 72 12 [2,1,11,5,9,8,7,0,6,4] [] [] t170899 = true := by
  decide +kernel
def t170898 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t170898_ok : checkTreeNode 11 72 12 [2,1,0,5,9,8,7,0,6,4] [11] [] t170898 = true := by
  decide +kernel
def t170897 : CertTree := (.conflictDup 4 6 7 10)
theorem t170897_ok : checkTreeNode 11 72 12 [2,1,0,5,8,11,7,9,6,4] [] [] t170897 = true := by
  decide +kernel
def t170896 : CertTree := (.conflictDup 0 4 7 10)
theorem t170896_ok : checkTreeNode 11 72 12 [2,1,11,5,8,0,7,9,6,4] [] [] t170896 = true := by
  decide +kernel
def t170895 : CertTree := (.dual 9998 [(667,p 0x4c731439882c518820c2),(666,p 0x44731439882c418820c2)] [])
theorem t170895_ok : checkTreeNode 11 72 12 [2,1,0,5,8,0,7,9,6,4] [11] [] t170895 = true := by
  decide +kernel
def t170894 : CertTree := (.conflictDup 4 6 7 9)
theorem t170894_ok : checkTreeNode 11 72 12 [2,1,0,5,8,9,7,11,6,4] [] [] t170894 = true := by
  decide +kernel
def t170893 : CertTree := (.conflictDup 2 4 5 7)
theorem t170893_ok : checkTreeNode 11 72 12 [2,1,11,5,8,9,7,0,6,4] [] [] t170893 = true := by
  decide +kernel
def t170892 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t170892_ok : checkTreeNode 11 72 12 [2,1,0,5,8,9,7,0,6,4] [11] [] t170892 = true := by
  decide +kernel
def t170891 : CertTree := (.conflictDup 4 6 7 10)
theorem t170891_ok : checkTreeNode 11 72 12 [2,1,0,5,11,7,9,8,6,4] [] [] t170891 = true := by
  decide +kernel
def t170890 : CertTree := (.conflictDup 0 3 7 9)
theorem t170890_ok : checkTreeNode 11 72 12 [2,1,11,5,0,7,9,8,6,4] [] [] t170890 = true := by
  decide +kernel
def t170889 : CertTree := (.dual 10001 [(263,p 0x22394834518828c2),(1053,p 0x1e31482c418820c2),(789,p 0x294a)] [])
theorem t170889_ok : checkTreeNode 11 72 12 [2,1,0,5,0,7,9,8,6,4] [11] [] t170889 = true := by
  decide +kernel
def t170888 : CertTree := (.conflictDup 3 6 7 10)
theorem t170888_ok : checkTreeNode 11 72 12 [2,1,0,5,9,7,8,11,6,4] [] [] t170888 = true := by
  decide +kernel
def t170887 : CertTree := (.conflictDup 2 4 4 6)
theorem t170887_ok : checkTreeNode 11 72 12 [2,1,11,5,9,7,8,0,6,4] [] [] t170887 = true := by
  decide +kernel
def t170886 : CertTree := (.branch false t198433 [(2,t198434),(7,t198435)])
theorem t170886_ok : checkTreeNode 11 72 12 [2,1,0,5,9,7,8,0,6,4] [11] [] t170886 = true := by
  dsimp only [t170886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198433_ok,t198434_ok,t198435_ok]
  decide +kernel
def t170885 : CertTree := (.conflictDup 3 6 6 8)
theorem t170885_ok : checkTreeNode 11 72 12 [2,1,0,5,8,7,9,11,6,4] [] [] t170885 = true := by
  decide +kernel
def t170884 : CertTree := (.conflictDup 2 4 5 7)
theorem t170884_ok : checkTreeNode 11 72 12 [2,1,11,5,8,7,9,0,6,4] [] [] t170884 = true := by
  decide +kernel
def t170883 : CertTree := (.branch false t198430 [(2,t198431),(7,t198432)])
theorem t170883_ok : checkTreeNode 11 72 12 [2,1,0,5,8,7,9,0,6,4] [11] [] t170883 = true := by
  dsimp only [t170883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198430_ok,t198431_ok,t198432_ok]
  decide +kernel
def t170882 : CertTree := (.conflictDup 4 6 7 10)
theorem t170882_ok : checkTreeNode 11 72 12 [2,1,0,5,7,11,9,8,6,4] [] [] t170882 = true := by
  decide +kernel
def t170881 : CertTree := (.conflictDup 0 3 7 9)
theorem t170881_ok : checkTreeNode 11 72 12 [2,1,11,5,7,0,9,8,6,4] [] [] t170881 = true := by
  decide +kernel
def t170880 : CertTree := (.dual 16 [(1,p 0x3c631431882c518828c2),(1,p 0x3c631431882c418820c2),(8,p 0x318c)] [])
theorem t170880_ok : checkTreeNode 11 72 12 [2,1,0,5,7,0,9,8,6,4] [11] [] t170880 = true := by
  decide +kernel
def t170879 : CertTree := (.advance 3 5 t198429)
theorem t170879_ok : checkTreeNode 11 72 12 [2,1,0,5,7,9,11,8,6,4] [] [] t170879 = true := by
  dsimp only [t170879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198429_ok]
  decide +kernel
def t170878 : CertTree := (.conflictDup 0 3 7 9)
theorem t170878_ok : checkTreeNode 11 72 12 [2,1,11,5,7,9,0,8,6,4] [] [] t170878 = true := by
  decide +kernel
def t170877 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t170877_ok : checkTreeNode 11 72 12 [2,1,0,5,7,9,0,8,6,4] [11] [] t170877 = true := by
  decide +kernel
def t170876 : CertTree := (.conflictDup 5 7 7 10)
theorem t170876_ok : checkTreeNode 11 72 12 [2,1,0,5,7,11,8,9,6,4] [] [] t170876 = true := by
  decide +kernel
def t170875 : CertTree := (.conflictDup 0 4 7 10)
theorem t170875_ok : checkTreeNode 11 72 12 [2,1,11,5,7,0,8,9,6,4] [] [] t170875 = true := by
  decide +kernel
def t170874 : CertTree := (.dual 16 [(1,p 0x3c631431882c518828c2),(1,p 0x3c631431882c418820c2),(8,p 0x318c)] [])
theorem t170874_ok : checkTreeNode 11 72 12 [2,1,0,5,7,0,8,9,6,4] [11] [] t170874 = true := by
  decide +kernel
def t170873 : CertTree := (.conflictDup 3 6 7 10)
theorem t170873_ok : checkTreeNode 11 72 12 [2,1,0,5,7,9,8,11,6,4] [] [] t170873 = true := by
  decide +kernel
def t170872 : CertTree := (.conflictDup 1 4 5 7)
theorem t170872_ok : checkTreeNode 11 72 12 [2,1,11,5,7,9,8,0,6,4] [] [] t170872 = true := by
  decide +kernel
def t170871 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t170871_ok : checkTreeNode 11 72 12 [2,1,0,5,7,9,8,0,6,4] [11] [] t170871 = true := by
  decide +kernel
def t170870 : CertTree := (.conflictDup 5 7 7 9)
theorem t170870_ok : checkTreeNode 11 72 12 [2,1,0,5,7,8,9,11,6,4] [] [] t170870 = true := by
  decide +kernel
def t170869 : CertTree := (.conflictDup 1 4 5 7)
theorem t170869_ok : checkTreeNode 11 72 12 [2,1,11,5,7,8,9,0,6,4] [] [] t170869 = true := by
  decide +kernel
def t170868 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t170868_ok : checkTreeNode 11 72 12 [2,1,0,5,7,8,9,0,6,4] [11] [] t170868 = true := by
  decide +kernel
def t170867 : CertTree := (.conflictDup 1 3 8 10)
theorem t170867_ok : checkTreeNode 11 72 12 [2,1,11,5,10,9,7,6,8,4] [] [] t170867 = true := by
  decide +kernel
def t170866 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t170866_ok : checkTreeNode 11 72 12 [2,1,0,5,10,9,7,6,8,4] [11] [] t170866 = true := by
  decide +kernel
def t170865 : CertTree := (.conflictDup 0 4 7 10)
theorem t170865_ok : checkTreeNode 11 72 12 [2,1,11,5,7,10,8,6,9,4] [] [] t170865 = true := by
  decide +kernel
def t170864 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t170864_ok : checkTreeNode 11 72 12 [2,1,0,5,7,10,8,6,9,4] [11] [] t170864 = true := by
  decide +kernel
def t170863 : CertTree := (.conflictDup 2 5 7 10)
theorem t170863_ok : checkTreeNode 11 72 12 [2,1,11,5,7,8,6,10,9,4] [] [] t170863 = true := by
  decide +kernel
def t170862 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t170862_ok : checkTreeNode 11 72 12 [2,1,0,5,7,8,6,10,9,4] [11] [] t170862 = true := by
  decide +kernel
def t135011 : CertTree := (.branch false t170904 [(2,t170905),(5,t170906)])
theorem t135011_ok : checkTreeNode 11 72 11 [2,1,0,5,9,0,8,7,6,4] [] [] t135011 = true := by
  dsimp only [t135011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170904_ok,t170905_ok,t170906_ok]
  decide +kernel
def t135010 : CertTree := (.branch false t170901 [(2,t170902),(4,t170903)])
theorem t135010_ok : checkTreeNode 11 72 11 [2,1,0,5,0,9,7,8,6,4] [] [] t135010 = true := by
  dsimp only [t135010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170901_ok,t170902_ok,t170903_ok]
  decide +kernel
def t135009 : CertTree := (.branch false t170898 [(2,t170899),(7,t170900)])
theorem t135009_ok : checkTreeNode 11 72 11 [2,1,0,5,9,8,7,0,6,4] [] [] t135009 = true := by
  dsimp only [t135009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170898_ok,t170899_ok,t170900_ok]
  decide +kernel
def t135008 : CertTree := (.branch false t170895 [(2,t170896),(5,t170897)])
theorem t135008_ok : checkTreeNode 11 72 11 [2,1,0,5,8,0,7,9,6,4] [] [] t135008 = true := by
  dsimp only [t135008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170895_ok,t170896_ok,t170897_ok]
  decide +kernel
def t135007 : CertTree := (.branch false t170892 [(2,t170893),(7,t170894)])
theorem t135007_ok : checkTreeNode 11 72 11 [2,1,0,5,8,9,7,0,6,4] [] [] t135007 = true := by
  dsimp only [t135007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170892_ok,t170893_ok,t170894_ok]
  decide +kernel
def t135006 : CertTree := (.branch false t170889 [(2,t170890),(4,t170891)])
theorem t135006_ok : checkTreeNode 11 72 11 [2,1,0,5,0,7,9,8,6,4] [] [] t135006 = true := by
  dsimp only [t135006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170889_ok,t170890_ok,t170891_ok]
  decide +kernel
def t135005 : CertTree := (.branch false t170886 [(2,t170887),(7,t170888)])
theorem t135005_ok : checkTreeNode 11 72 11 [2,1,0,5,9,7,8,0,6,4] [] [] t135005 = true := by
  dsimp only [t135005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170886_ok,t170887_ok,t170888_ok]
  decide +kernel
def t135004 : CertTree := (.branch false t170883 [(2,t170884),(7,t170885)])
theorem t135004_ok : checkTreeNode 11 72 11 [2,1,0,5,8,7,9,0,6,4] [] [] t135004 = true := by
  dsimp only [t135004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170883_ok,t170884_ok,t170885_ok]
  decide +kernel
def t135003 : CertTree := (.branch false t170880 [(2,t170881),(5,t170882)])
theorem t135003_ok : checkTreeNode 11 72 11 [2,1,0,5,7,0,9,8,6,4] [] [] t135003 = true := by
  dsimp only [t135003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170880_ok,t170881_ok,t170882_ok]
  decide +kernel
def t135002 : CertTree := (.branch false t170877 [(2,t170878),(6,t170879)])
theorem t135002_ok : checkTreeNode 11 72 11 [2,1,0,5,7,9,0,8,6,4] [] [] t135002 = true := by
  dsimp only [t135002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170877_ok,t170878_ok,t170879_ok]
  decide +kernel
def t135001 : CertTree := (.branch false t170874 [(2,t170875),(5,t170876)])
theorem t135001_ok : checkTreeNode 11 72 11 [2,1,0,5,7,0,8,9,6,4] [] [] t135001 = true := by
  dsimp only [t135001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170874_ok,t170875_ok,t170876_ok]
  decide +kernel
def t135000 : CertTree := (.branch false t170871 [(2,t170872),(7,t170873)])
theorem t135000_ok : checkTreeNode 11 72 11 [2,1,0,5,7,9,8,0,6,4] [] [] t135000 = true := by
  dsimp only [t135000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170871_ok,t170872_ok,t170873_ok]
  decide +kernel
def t134999 : CertTree := (.branch false t170868 [(2,t170869),(7,t170870)])
theorem t134999_ok : checkTreeNode 11 72 11 [2,1,0,5,7,8,9,0,6,4] [] [] t134999 = true := by
  dsimp only [t134999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170868_ok,t170869_ok,t170870_ok]
  decide +kernel
def t134998 : CertTree := (.branch false t170866 [(2,t170867)])
theorem t134998_ok : checkTreeNode 11 72 11 [2,1,0,5,10,9,7,6,8,4] [] [] t134998 = true := by
  dsimp only [t134998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170866_ok,t170867_ok]
  decide +kernel
def t134997 : CertTree := (.conflictDup 0 4 7 10)
theorem t134997_ok : checkTreeNode 11 72 11 [2,1,10,5,0,9,7,6,8,4] [] [] t134997 = true := by
  decide +kernel
def t134996 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134996_ok : checkTreeNode 11 72 11 [2,1,0,5,0,9,7,6,8,4] [10] [] t134996 = true := by
  decide +kernel
def t134995 : CertTree := (.conflictDup 3 5 8 10)
theorem t134995_ok : checkTreeNode 11 72 11 [2,1,0,5,9,8,7,6,10,4] [] [] t134995 = true := by
  decide +kernel
def t134994 : CertTree := (.conflictDup 0 3 6 8)
theorem t134994_ok : checkTreeNode 11 72 11 [2,1,10,5,9,8,7,6,0,4] [] [] t134994 = true := by
  decide +kernel
def t134993 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134993_ok : checkTreeNode 11 72 11 [2,1,0,5,9,8,7,6,0,4] [10] [] t134993 = true := by
  decide +kernel
def t134992 : CertTree := (.conflictDup 3 5 6 8)
theorem t134992_ok : checkTreeNode 11 72 11 [2,1,0,5,10,7,9,6,8,4] [] [] t134992 = true := by
  decide +kernel
def t134991 : CertTree := (.conflictDup 0 4 7 10)
theorem t134991_ok : checkTreeNode 11 72 11 [2,1,10,5,0,7,9,6,8,4] [] [] t134991 = true := by
  decide +kernel
def t134990 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134990_ok : checkTreeNode 11 72 11 [2,1,0,5,0,7,9,6,8,4] [10] [] t134990 = true := by
  decide +kernel
def t134989 : CertTree := (.branch false t170864 [(2,t170865)])
theorem t134989_ok : checkTreeNode 11 72 11 [2,1,0,5,7,10,8,6,9,4] [] [] t134989 = true := by
  dsimp only [t134989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170864_ok,t170865_ok]
  decide +kernel
def t134988 : CertTree := (.conflictDup 0 3 8 10)
theorem t134988_ok : checkTreeNode 11 72 11 [2,1,10,5,7,0,8,6,9,4] [] [] t134988 = true := by
  decide +kernel
def t134987 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134987_ok : checkTreeNode 11 72 11 [2,1,0,5,7,0,8,6,9,4] [10] [] t134987 = true := by
  decide +kernel
def t134986 : CertTree := (.conflictDup 6 8 8 10)
theorem t134986_ok : checkTreeNode 11 72 11 [2,1,0,5,7,9,8,6,10,4] [] [] t134986 = true := by
  decide +kernel
def t134985 : CertTree := (.conflictDup 1 5 5 8)
theorem t134985_ok : checkTreeNode 11 72 11 [2,1,10,5,7,9,8,6,0,4] [] [] t134985 = true := by
  decide +kernel
def t134984 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134984_ok : checkTreeNode 11 72 11 [2,1,0,5,7,9,8,6,0,4] [10] [] t134984 = true := by
  decide +kernel
def t134983 : CertTree := (.conflictDup 3 5 6 8)
theorem t134983_ok : checkTreeNode 11 72 11 [2,1,0,5,10,8,6,9,7,4] [] [] t134983 = true := by
  decide +kernel
def t134982 : CertTree := (.conflictDup 1 3 8 10)
theorem t134982_ok : checkTreeNode 11 72 11 [2,1,10,5,0,8,6,9,7,4] [] [] t134982 = true := by
  decide +kernel
def t134981 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t134981_ok : checkTreeNode 11 72 11 [2,1,0,5,0,8,6,9,7,4] [10] [] t134981 = true := by
  decide +kernel
def t134980 : CertTree := (.conflictDup 5 7 7 9)
theorem t134980_ok : checkTreeNode 11 72 11 [2,1,0,5,8,10,6,9,7,4] [] [] t134980 = true := by
  decide +kernel
def t134979 : CertTree := (.conflictDup 1 3 8 10)
theorem t134979_ok : checkTreeNode 11 72 11 [2,1,10,5,8,0,6,9,7,4] [] [] t134979 = true := by
  decide +kernel
def t134978 : CertTree := (.dual 6 [(1,p 0x447314318824418820c2)] [])
theorem t134978_ok : checkTreeNode 11 72 11 [2,1,0,5,8,0,6,9,7,4] [10] [] t134978 = true := by
  decide +kernel
def t134977 : CertTree := (.conflictDup 4 6 7 9)
theorem t134977_ok : checkTreeNode 11 72 11 [2,1,0,5,8,9,6,10,7,4] [] [] t134977 = true := by
  decide +kernel
def t134976 : CertTree := (.conflictDup 1 3 8 10)
theorem t134976_ok : checkTreeNode 11 72 11 [2,1,10,5,8,9,6,0,7,4] [] [] t134976 = true := by
  decide +kernel
def t134975 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t134975_ok : checkTreeNode 11 72 11 [2,1,0,5,8,9,6,0,7,4] [10] [] t134975 = true := by
  decide +kernel
def t134974 : CertTree := (.conflictDup 4 6 7 10)
theorem t134974_ok : checkTreeNode 11 72 11 [2,1,0,5,9,10,6,7,8,4] [] [] t134974 = true := by
  decide +kernel
def t134973 : CertTree := (.conflictDup 2 4 7 9)
theorem t134973_ok : checkTreeNode 11 72 11 [2,1,10,5,9,0,6,7,8,4] [] [] t134973 = true := by
  decide +kernel
def t134972 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134972_ok : checkTreeNode 11 72 11 [2,1,0,5,9,0,6,7,8,4] [10] [] t134972 = true := by
  decide +kernel
def t134971 : CertTree := (.conflictDup 4 6 7 9)
theorem t134971_ok : checkTreeNode 11 72 11 [2,1,0,5,10,7,6,9,8,4] [] [] t134971 = true := by
  decide +kernel
def t134970 : CertTree := (.conflictDup 2 4 6 8)
theorem t134970_ok : checkTreeNode 11 72 11 [2,1,10,5,0,7,6,9,8,4] [] [] t134970 = true := by
  decide +kernel
def t134969 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t134969_ok : checkTreeNode 11 72 11 [2,1,0,5,0,7,6,9,8,4] [10] [] t134969 = true := by
  decide +kernel
def t134968 : CertTree := (.conflictDup 4 7 7 10)
theorem t134968_ok : checkTreeNode 11 72 11 [2,1,0,5,9,7,6,10,8,4] [] [] t134968 = true := by
  decide +kernel
def t134967 : CertTree := (.conflictDup 0 3 5 7)
theorem t134967_ok : checkTreeNode 11 72 11 [2,1,10,5,9,7,6,0,8,4] [] [] t134967 = true := by
  decide +kernel
def t134966 : CertTree := (.dual 10004 [(385,p 0x15290714830941442083c718830c2),(769,p 0x54941c4a0c24418820c2)] [])
theorem t134966_ok : checkTreeNode 11 72 11 [2,1,0,5,9,7,6,0,8,4] [10] [] t134966 = true := by
  decide +kernel
def t134965 : CertTree := (.conflictDup 4 6 7 9)
theorem t134965_ok : checkTreeNode 11 72 11 [2,1,0,5,7,10,6,8,9,4] [] [] t134965 = true := by
  decide +kernel
def t134964 : CertTree := (.conflictDup 0 3 8 10)
theorem t134964_ok : checkTreeNode 11 72 11 [2,1,10,5,7,0,6,8,9,4] [] [] t134964 = true := by
  decide +kernel
def t134963 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134963_ok : checkTreeNode 11 72 11 [2,1,0,5,7,0,6,8,9,4] [10] [] t134963 = true := by
  decide +kernel
def t134962 : CertTree := (.conflictDup 6 8 8 10)
theorem t134962_ok : checkTreeNode 11 72 11 [2,1,0,5,7,9,6,8,10,4] [] [] t134962 = true := by
  decide +kernel
def t134961 : CertTree := (.conflictDup 1 5 5 8)
theorem t134961_ok : checkTreeNode 11 72 11 [2,1,10,5,7,9,6,8,0,4] [] [] t134961 = true := by
  decide +kernel
def t134960 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134960_ok : checkTreeNode 11 72 11 [2,1,0,5,7,9,6,8,0,4] [10] [] t134960 = true := by
  decide +kernel
def t134959 : CertTree := (.branch false t170862 [(2,t170863)])
theorem t134959_ok : checkTreeNode 11 72 11 [2,1,0,5,7,8,6,10,9,4] [] [] t134959 = true := by
  dsimp only [t134959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170862_ok,t170863_ok]
  decide +kernel
def t134958 : CertTree := (.conflictDup 0 3 8 10)
theorem t134958_ok : checkTreeNode 11 72 11 [2,1,10,5,7,8,6,0,9,4] [] [] t134958 = true := by
  decide +kernel
def t134957 : CertTree := (.dual 10004 [(385,p 0x15290714830941442083c718830c2),(769,p 0x54941c4a0c24418820c2)] [])
theorem t134957_ok : checkTreeNode 11 72 11 [2,1,0,5,7,8,6,0,9,4] [10] [] t134957 = true := by
  decide +kernel
def t96032 : CertTree := (.conflictDup 5 7 7 10)
theorem t96032_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,8,7,6,4] [] [] t96032 = true := by
  decide +kernel
def t96031 : CertTree := (.advance 8 10 t135011)
theorem t96031_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,8,7,6,4] [] [] t96031 = true := by
  dsimp only [t96031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135011_ok]
  decide +kernel
def t96030 : CertTree := (.conflictDup 1 3 8 10)
theorem t96030_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,8,7,6,4] [] [] t96030 = true := by
  decide +kernel
def t96029 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96029_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,8,7,6,4] [9] [] t96029 = true := by
  decide +kernel
def t96028 : CertTree := (.conflictDup 5 7 7 10)
theorem t96028_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,9,7,6,4] [] [] t96028 = true := by
  decide +kernel
def t96027 : CertTree := (.conflictDup 4 6 7 10)
theorem t96027_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,0,7,6,4] [] [] t96027 = true := by
  decide +kernel
def t96026 : CertTree := (.conflictDup 1 3 8 10)
theorem t96026_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,0,7,6,4] [] [] t96026 = true := by
  decide +kernel
def t96025 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t96025_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,0,7,6,4] [9] [] t96025 = true := by
  decide +kernel
def t96024 : CertTree := (.advance 8 10 t135010)
theorem t96024_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,7,8,6,4] [] [] t96024 = true := by
  dsimp only [t96024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135010_ok]
  decide +kernel
def t96023 : CertTree := (.conflictDup 3 5 7 9)
theorem t96023_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,7,8,6,4] [] [] t96023 = true := by
  decide +kernel
def t96022 : CertTree := (.conflictDup 1 3 8 10)
theorem t96022_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,7,8,6,4] [] [] t96022 = true := by
  decide +kernel
def t96021 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96021_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,7,8,6,4] [9] [] t96021 = true := by
  decide +kernel
def t96020 : CertTree := (.conflictDup 5 7 7 9)
theorem t96020_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,7,9,6,4] [] [] t96020 = true := by
  decide +kernel
def t96019 : CertTree := (.advance 8 10 t135009)
theorem t96019_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,7,0,6,4] [] [] t96019 = true := by
  dsimp only [t96019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135009_ok]
  decide +kernel
def t96018 : CertTree := (.conflictDup 1 3 8 10)
theorem t96018_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,7,0,6,4] [] [] t96018 = true := by
  decide +kernel
def t96017 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t96017_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,7,0,6,4] [9] [] t96017 = true := by
  decide +kernel
def t96016 : CertTree := (.advance 8 10 t135008)
theorem t96016_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,7,9,6,4] [] [] t96016 = true := by
  dsimp only [t96016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135008_ok]
  decide +kernel
def t96015 : CertTree := (.advance 8 10 t135007)
theorem t96015_ok : checkTreeNode 11 72 10 [2,1,0,5,8,9,7,0,6,4] [] [] t96015 = true := by
  dsimp only [t96015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135007_ok]
  decide +kernel
def t96014 : CertTree := (.conflictDup 1 3 8 10)
theorem t96014_ok : checkTreeNode 11 72 10 [2,1,9,5,8,0,7,0,6,4] [] [] t96014 = true := by
  decide +kernel
def t96013 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t96013_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,7,0,6,4] [9] [] t96013 = true := by
  decide +kernel
def t96012 : CertTree := (.advance 8 10 t135006)
theorem t96012_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,9,8,6,4] [] [] t96012 = true := by
  dsimp only [t96012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135006_ok]
  decide +kernel
def t96011 : CertTree := (.conflictDup 3 5 7 9)
theorem t96011_ok : checkTreeNode 11 72 10 [2,1,0,5,9,7,0,8,6,4] [] [] t96011 = true := by
  decide +kernel
def t96010 : CertTree := (.conflictDup 1 3 8 10)
theorem t96010_ok : checkTreeNode 11 72 10 [2,1,9,5,0,7,0,8,6,4] [] [] t96010 = true := by
  decide +kernel
def t96009 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t96009_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,0,8,6,4] [9] [] t96009 = true := by
  decide +kernel
def t96008 : CertTree := (.conflictDup 5 7 7 9)
theorem t96008_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,8,9,6,4] [] [] t96008 = true := by
  decide +kernel
def t96007 : CertTree := (.advance 8 10 t135005)
theorem t96007_ok : checkTreeNode 11 72 10 [2,1,0,5,9,7,8,0,6,4] [] [] t96007 = true := by
  dsimp only [t96007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135005_ok]
  decide +kernel
def t96006 : CertTree := (.conflictDup 1 3 8 10)
theorem t96006_ok : checkTreeNode 11 72 10 [2,1,9,5,0,7,8,0,6,4] [] [] t96006 = true := by
  decide +kernel
def t96005 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t96005_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,8,0,6,4] [9] [] t96005 = true := by
  decide +kernel
def t96004 : CertTree := (.conflictDup 4 6 7 9)
theorem t96004_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,0,9,6,4] [] [] t96004 = true := by
  decide +kernel
def t96003 : CertTree := (.advance 8 10 t135004)
theorem t96003_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,9,0,6,4] [] [] t96003 = true := by
  dsimp only [t96003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135004_ok]
  decide +kernel
def t96002 : CertTree := (.conflictDup 1 3 8 10)
theorem t96002_ok : checkTreeNode 11 72 10 [2,1,9,5,8,7,0,0,6,4] [] [] t96002 = true := by
  decide +kernel
def t96001 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t96001_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,0,0,6,4] [9] [] t96001 = true := by
  decide +kernel
def t96000 : CertTree := (.advance 8 10 t135003)
theorem t96000_ok : checkTreeNode 11 72 10 [2,1,0,5,7,0,9,8,6,4] [] [] t96000 = true := by
  dsimp only [t96000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135003_ok]
  decide +kernel
def t95999 : CertTree := (.advance 8 10 t135002)
theorem t95999_ok : checkTreeNode 11 72 10 [2,1,0,5,7,9,0,8,6,4] [] [] t95999 = true := by
  dsimp only [t95999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135002_ok]
  decide +kernel
def t95998 : CertTree := (.conflictDup 1 3 8 10)
theorem t95998_ok : checkTreeNode 11 72 10 [2,1,9,5,7,0,0,8,6,4] [] [] t95998 = true := by
  decide +kernel
def t95997 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t95997_ok : checkTreeNode 11 72 10 [2,1,0,5,7,0,0,8,6,4] [9] [] t95997 = true := by
  decide +kernel
def t95996 : CertTree := (.advance 8 10 t135001)
theorem t95996_ok : checkTreeNode 11 72 10 [2,1,0,5,7,0,8,9,6,4] [] [] t95996 = true := by
  dsimp only [t95996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135001_ok]
  decide +kernel
def t95995 : CertTree := (.advance 8 10 t135000)
theorem t95995_ok : checkTreeNode 11 72 10 [2,1,0,5,7,9,8,0,6,4] [] [] t95995 = true := by
  dsimp only [t95995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135000_ok]
  decide +kernel
def t95994 : CertTree := (.conflictDup 1 3 8 10)
theorem t95994_ok : checkTreeNode 11 72 10 [2,1,9,5,7,0,8,0,6,4] [] [] t95994 = true := by
  decide +kernel
def t95993 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t95993_ok : checkTreeNode 11 72 10 [2,1,0,5,7,0,8,0,6,4] [9] [] t95993 = true := by
  decide +kernel
def t95992 : CertTree := (.conflictDup 4 6 7 9)
theorem t95992_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,0,9,6,4] [] [] t95992 = true := by
  decide +kernel
def t95991 : CertTree := (.advance 8 10 t134999)
theorem t95991_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,9,0,6,4] [] [] t95991 = true := by
  dsimp only [t95991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134999_ok]
  decide +kernel
def t95990 : CertTree := (.conflictDup 1 3 8 10)
theorem t95990_ok : checkTreeNode 11 72 10 [2,1,9,5,7,8,0,0,6,4] [] [] t95990 = true := by
  decide +kernel
def t95989 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t95989_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,0,0,6,4] [9] [] t95989 = true := by
  decide +kernel
def t95988 : CertTree := (.conflictDup 5 7 7 10)
theorem t95988_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,8,6,7,4] [] [] t95988 = true := by
  decide +kernel
def t95987 : CertTree := (.conflictDup 3 5 6 8)
theorem t95987_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,8,6,7,4] [] [] t95987 = true := by
  decide +kernel
def t95986 : CertTree := (.conflictDup 0 4 7 10)
theorem t95986_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,8,6,7,4] [] [] t95986 = true := by
  decide +kernel
def t95985 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95985_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,8,6,7,4] [9] [] t95985 = true := by
  decide +kernel
def t95984 : CertTree := (.conflictDup 5 7 7 10)
theorem t95984_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,9,6,7,4] [] [] t95984 = true := by
  decide +kernel
def t95983 : CertTree := (.conflictDup 4 6 7 10)
theorem t95983_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,0,6,7,4] [] [] t95983 = true := by
  decide +kernel
def t95982 : CertTree := (.conflictDup 0 4 7 10)
theorem t95982_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,0,6,7,4] [] [] t95982 = true := by
  decide +kernel
def t95981 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t95981_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,0,6,7,4] [9] [] t95981 = true := by
  decide +kernel
def t95980 : CertTree := (.branch false t134996 [(2,t134997),(4,t134998)])
theorem t95980_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,7,6,8,4] [] [] t95980 = true := by
  dsimp only [t95980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134996_ok,t134997_ok,t134998_ok]
  decide +kernel
def t95979 : CertTree := (.conflictDup 3 5 7 9)
theorem t95979_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,7,6,8,4] [] [] t95979 = true := by
  decide +kernel
def t95978 : CertTree := (.conflictDup 0 3 8 10)
theorem t95978_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,7,6,8,4] [] [] t95978 = true := by
  decide +kernel
def t95977 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95977_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,7,6,8,4] [9] [] t95977 = true := by
  decide +kernel
def t95976 : CertTree := (.conflictDup 6 8 8 10)
theorem t95976_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,7,6,9,4] [] [] t95976 = true := by
  decide +kernel
def t95975 : CertTree := (.branch false t134993 [(2,t134994),(8,t134995)])
theorem t95975_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,7,6,0,4] [] [] t95975 = true := by
  dsimp only [t95975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134993_ok,t134994_ok,t134995_ok]
  decide +kernel
def t95974 : CertTree := (.conflictDup 1 4 5 7)
theorem t95974_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,7,6,0,4] [] [] t95974 = true := by
  decide +kernel
def t95973 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t95973_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,7,6,0,4] [9] [] t95973 = true := by
  decide +kernel
def t95972 : CertTree := (.branch false t134990 [(2,t134991),(4,t134992)])
theorem t95972_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,9,6,8,4] [] [] t95972 = true := by
  dsimp only [t95972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134990_ok,t134991_ok,t134992_ok]
  decide +kernel
def t95971 : CertTree := (.conflictDup 3 5 7 9)
theorem t95971_ok : checkTreeNode 11 72 10 [2,1,0,5,9,7,0,6,8,4] [] [] t95971 = true := by
  decide +kernel
def t95970 : CertTree := (.conflictDup 0 3 8 10)
theorem t95970_ok : checkTreeNode 11 72 10 [2,1,9,5,0,7,0,6,8,4] [] [] t95970 = true := by
  decide +kernel
def t95969 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t95969_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,0,6,8,4] [9] [] t95969 = true := by
  decide +kernel
def t95968 : CertTree := (.conflictDup 5 7 7 9)
theorem t95968_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,8,6,9,4] [] [] t95968 = true := by
  decide +kernel
def t95967 : CertTree := (.conflictDup 3 5 6 8)
theorem t95967_ok : checkTreeNode 11 72 10 [2,1,0,5,9,7,8,6,0,4] [] [] t95967 = true := by
  decide +kernel
def t95966 : CertTree := (.conflictDup 2 4 6 8)
theorem t95966_ok : checkTreeNode 11 72 10 [2,1,9,5,0,7,8,6,0,4] [] [] t95966 = true := by
  decide +kernel
def t95965 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t95965_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,8,6,0,4] [9] [] t95965 = true := by
  decide +kernel
def t95964 : CertTree := (.conflictDup 3 5 8 10)
theorem t95964_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,0,6,9,4] [] [] t95964 = true := by
  decide +kernel
def t95963 : CertTree := (.conflictDup 4 6 6 8)
theorem t95963_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,9,6,0,4] [] [] t95963 = true := by
  decide +kernel
def t95962 : CertTree := (.conflictDup 1 4 4 6)
theorem t95962_ok : checkTreeNode 11 72 10 [2,1,9,5,8,7,0,6,0,4] [] [] t95962 = true := by
  decide +kernel
def t95961 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839439c834518828c2),(1,p 0xa4a439ce)] [])
theorem t95961_ok : checkTreeNode 11 72 10 [2,1,0,5,8,7,0,6,0,4] [9] [] t95961 = true := by
  decide +kernel
def t95960 : CertTree := (.branch false t134987 [(2,t134988),(5,t134989)])
theorem t95960_ok : checkTreeNode 11 72 10 [2,1,0,5,7,0,8,6,9,4] [] [] t95960 = true := by
  dsimp only [t95960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134987_ok,t134988_ok,t134989_ok]
  decide +kernel
def t95959 : CertTree := (.branch false t134984 [(2,t134985),(8,t134986)])
theorem t95959_ok : checkTreeNode 11 72 10 [2,1,0,5,7,9,8,6,0,4] [] [] t95959 = true := by
  dsimp only [t95959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134984_ok,t134985_ok,t134986_ok]
  decide +kernel
def t95958 : CertTree := (.conflictDup 2 4 6 8)
theorem t95958_ok : checkTreeNode 11 72 10 [2,1,9,5,7,0,8,6,0,4] [] [] t95958 = true := by
  decide +kernel
def t95957 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t95957_ok : checkTreeNode 11 72 10 [2,1,0,5,7,0,8,6,0,4] [9] [] t95957 = true := by
  decide +kernel
def t95956 : CertTree := (.conflictDup 4 6 7 9)
theorem t95956_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,0,6,9,4] [] [] t95956 = true := by
  decide +kernel
def t95955 : CertTree := (.conflictDup 4 6 6 8)
theorem t95955_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,9,6,0,4] [] [] t95955 = true := by
  decide +kernel
def t95954 : CertTree := (.conflictDup 1 4 4 6)
theorem t95954_ok : checkTreeNode 11 72 10 [2,1,9,5,7,8,0,6,0,4] [] [] t95954 = true := by
  decide +kernel
def t95953 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839439c834518828c2),(1,p 0xa4a439ce)] [])
theorem t95953_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,0,6,0,4] [9] [] t95953 = true := by
  decide +kernel
def t95952 : CertTree := (.conflictDup 5 7 7 9)
theorem t95952_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,6,8,7,4] [] [] t95952 = true := by
  decide +kernel
def t95951 : CertTree := (.conflictDup 3 5 6 8)
theorem t95951_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,6,8,7,4] [] [] t95951 = true := by
  decide +kernel
def t95950 : CertTree := (.conflictDup 1 4 7 9)
theorem t95950_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,6,8,7,4] [] [] t95950 = true := by
  decide +kernel
def t95949 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95949_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,6,8,7,4] [9] [] t95949 = true := by
  decide +kernel
def t95948 : CertTree := (.branch false t134981 [(2,t134982),(4,t134983)])
theorem t95948_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,6,9,7,4] [] [] t95948 = true := by
  dsimp only [t95948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134981_ok,t134982_ok,t134983_ok]
  decide +kernel
def t95947 : CertTree := (.conflictDup 3 5 5 7)
theorem t95947_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,6,0,7,4] [] [] t95947 = true := by
  decide +kernel
def t95946 : CertTree := (.conflictDup 2 4 5 7)
theorem t95946_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,6,0,7,4] [] [] t95946 = true := by
  decide +kernel
def t95945 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t95945_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,6,0,7,4] [9] [] t95945 = true := by
  decide +kernel
def t95944 : CertTree := (.branch false t134978 [(2,t134979),(5,t134980)])
theorem t95944_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,6,9,7,4] [] [] t95944 = true := by
  dsimp only [t95944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134978_ok,t134979_ok,t134980_ok]
  decide +kernel
def t95943 : CertTree := (.branch false t134975 [(2,t134976),(7,t134977)])
theorem t95943_ok : checkTreeNode 11 72 10 [2,1,0,5,8,9,6,0,7,4] [] [] t95943 = true := by
  dsimp only [t95943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134975_ok,t134976_ok,t134977_ok]
  decide +kernel
def t95942 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t95942_ok : checkTreeNode 11 72 10 [2,1,9,5,8,0,6,0,7,4] [] [] t95942 = true := by
  decide +kernel
def t95941 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t95941_ok : checkTreeNode 11 72 10 [2,1,0,5,8,0,6,0,7,4] [9] [] t95941 = true := by
  decide +kernel
def t95940 : CertTree := (.conflictDup 5 7 7 9)
theorem t95940_ok : checkTreeNode 11 72 10 [2,1,0,5,0,9,6,7,8,4] [] [] t95940 = true := by
  decide +kernel
def t95939 : CertTree := (.branch false t134972 [(2,t134973),(5,t134974)])
theorem t95939_ok : checkTreeNode 11 72 10 [2,1,0,5,9,0,6,7,8,4] [] [] t95939 = true := by
  dsimp only [t95939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134972_ok,t134973_ok,t134974_ok]
  decide +kernel
def t95938 : CertTree := (.conflictDup 0 3 8 10)
theorem t95938_ok : checkTreeNode 11 72 10 [2,1,9,5,0,0,6,7,8,4] [] [] t95938 = true := by
  decide +kernel
def t95937 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95937_ok : checkTreeNode 11 72 10 [2,1,0,5,0,0,6,7,8,4] [9] [] t95937 = true := by
  decide +kernel
def t95936 : CertTree := (.conflictDup 6 8 8 10)
theorem t95936_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,6,7,9,4] [] [] t95936 = true := by
  decide +kernel
def t95935 : CertTree := (.conflictDup 3 5 5 7)
theorem t95935_ok : checkTreeNode 11 72 10 [2,1,0,5,9,8,6,7,0,4] [] [] t95935 = true := by
  decide +kernel
def t95934 : CertTree := (.conflictDup 2 4 5 7)
theorem t95934_ok : checkTreeNode 11 72 10 [2,1,9,5,0,8,6,7,0,4] [] [] t95934 = true := by
  decide +kernel
def t95933 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t95933_ok : checkTreeNode 11 72 10 [2,1,0,5,0,8,6,7,0,4] [9] [] t95933 = true := by
  decide +kernel
def t95932 : CertTree := (.branch false t134969 [(2,t134970),(4,t134971)])
theorem t95932_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,6,9,8,4] [] [] t95932 = true := by
  dsimp only [t95932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134969_ok,t134970_ok,t134971_ok]
  decide +kernel
def t95931 : CertTree := (.branch false t134966 [(2,t134967),(7,t134968)])
theorem t95931_ok : checkTreeNode 11 72 10 [2,1,0,5,9,7,6,0,8,4] [] [] t95931 = true := by
  dsimp only [t95931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134966_ok,t134967_ok,t134968_ok]
  decide +kernel
def t95930 : CertTree := (.conflictDup 0 3 8 10)
theorem t95930_ok : checkTreeNode 11 72 10 [2,1,9,5,0,7,6,0,8,4] [] [] t95930 = true := by
  decide +kernel
def t95929 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t95929_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,6,0,8,4] [9] [] t95929 = true := by
  decide +kernel
def t95928 : CertTree := (.conflictDup 5 7 8 10)
theorem t95928_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,6,8,9,4] [] [] t95928 = true := by
  decide +kernel
def t95927 : CertTree := (.conflictDup 3 5 6 8)
theorem t95927_ok : checkTreeNode 11 72 10 [2,1,0,5,9,7,6,8,0,4] [] [] t95927 = true := by
  decide +kernel
def t95926 : CertTree := (.conflictDup 2 4 6 8)
theorem t95926_ok : checkTreeNode 11 72 10 [2,1,9,5,0,7,6,8,0,4] [] [] t95926 = true := by
  decide +kernel
def t95925 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t95925_ok : checkTreeNode 11 72 10 [2,1,0,5,0,7,6,8,0,4] [9] [] t95925 = true := by
  decide +kernel
def t95924 : CertTree := (.branch false t134963 [(2,t134964),(5,t134965)])
theorem t95924_ok : checkTreeNode 11 72 10 [2,1,0,5,7,0,6,8,9,4] [] [] t95924 = true := by
  dsimp only [t95924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134963_ok,t134964_ok,t134965_ok]
  decide +kernel
def t95923 : CertTree := (.branch false t134960 [(2,t134961),(8,t134962)])
theorem t95923_ok : checkTreeNode 11 72 10 [2,1,0,5,7,9,6,8,0,4] [] [] t95923 = true := by
  dsimp only [t95923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134960_ok,t134961_ok,t134962_ok]
  decide +kernel
def t95922 : CertTree := (.conflictDup 2 4 6 8)
theorem t95922_ok : checkTreeNode 11 72 10 [2,1,9,5,7,0,6,8,0,4] [] [] t95922 = true := by
  decide +kernel
def t95921 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t95921_ok : checkTreeNode 11 72 10 [2,1,0,5,7,0,6,8,0,4] [9] [] t95921 = true := by
  decide +kernel
def t95920 : CertTree := (.branch false t134957 [(2,t134958),(7,t134959)])
theorem t95920_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,6,0,9,4] [] [] t95920 = true := by
  dsimp only [t95920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134957_ok,t134958_ok,t134959_ok]
  decide +kernel
def t95919 : CertTree := (.conflictDup 4 6 6 8)
theorem t95919_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,6,9,0,4] [] [] t95919 = true := by
  decide +kernel
def t95918 : CertTree := (.conflictDup 2 4 5 7)
theorem t95918_ok : checkTreeNode 11 72 10 [2,1,9,5,7,8,6,0,0,4] [] [] t95918 = true := by
  decide +kernel
def t95917 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t95917_ok : checkTreeNode 11 72 10 [2,1,0,5,7,8,6,0,0,4] [9] [] t95917 = true := by
  decide +kernel
def t58681 : CertTree := (.branch false t96029 [(2,t96030),(4,t96031),(5,t96032)])
theorem t58681_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,8,7,6,4] [] [] t58681 = true := by
  dsimp only [t58681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96029_ok,t96030_ok,t96031_ok,t96032_ok]
  decide +kernel
def t58680 : CertTree := (.branch false t96025 [(2,t96026),(4,t96027),(6,t96028)])
theorem t58680_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,0,7,6,4] [] [] t58680 = true := by
  dsimp only [t58680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96025_ok,t96026_ok,t96027_ok,t96028_ok]
  decide +kernel
def t58679 : CertTree := (.conflictDup 3 5 7 9)
theorem t58679_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,0,7,6,4] [] [] t58679 = true := by
  decide +kernel
def t58678 : CertTree := (.conflictDup 2 4 7 9)
theorem t58678_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,0,7,6,4] [] [] t58678 = true := by
  decide +kernel
def t58677 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t58677_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,0,7,6,4] [8] [] t58677 = true := by
  decide +kernel
def t58676 : CertTree := (.branch false t96021 [(2,t96022),(4,t96023),(5,t96024)])
theorem t58676_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,7,8,6,4] [] [] t58676 = true := by
  dsimp only [t58676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96021_ok,t96022_ok,t96023_ok,t96024_ok]
  decide +kernel
def t58675 : CertTree := (.branch false t96017 [(2,t96018),(4,t96019),(7,t96020)])
theorem t58675_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,7,0,6,4] [] [] t58675 = true := by
  dsimp only [t58675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96017_ok,t96018_ok,t96019_ok,t96020_ok]
  decide +kernel
def t58674 : CertTree := (.branch false t96013 [(2,t96014),(5,t96015),(7,t96016)])
theorem t58674_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,7,0,6,4] [] [] t58674 = true := by
  dsimp only [t58674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96013_ok,t96014_ok,t96015_ok,t96016_ok]
  decide +kernel
def t58673 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t58673_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,7,0,6,4] [] [] t58673 = true := by
  decide +kernel
def t58672 : CertTree := (.dual 10002 [(1667,p 0x54941c79a314824418820c2),(1666,p 0x21081a294a),(1667,p 0x1a294a)] [])
theorem t58672_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,7,0,6,4] [8] [] t58672 = true := by
  decide +kernel
def t58671 : CertTree := (.branch false t96009 [(2,t96010),(4,t96011),(6,t96012)])
theorem t58671_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,0,8,6,4] [] [] t58671 = true := by
  dsimp only [t58671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96009_ok,t96010_ok,t96011_ok,t96012_ok]
  decide +kernel
def t58670 : CertTree := (.branch false t96005 [(2,t96006),(4,t96007),(7,t96008)])
theorem t58670_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,8,0,6,4] [] [] t58670 = true := by
  dsimp only [t58670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96005_ok,t96006_ok,t96007_ok,t96008_ok]
  decide +kernel
def t58669 : CertTree := (.branch false t96001 [(2,t96002),(6,t96003),(7,t96004)])
theorem t58669_ok : checkTreeNode 11 72 9 [2,1,0,5,8,7,0,0,6,4] [] [] t58669 = true := by
  dsimp only [t58669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96001_ok,t96002_ok,t96003_ok,t96004_ok]
  decide +kernel
def t58668 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t58668_ok : checkTreeNode 11 72 9 [2,1,8,5,0,7,0,0,6,4] [] [] t58668 = true := by
  decide +kernel
def t58667 : CertTree := (.dual 10002 [(1667,p 0x5531ce61a314824418820c2),(1666,p 0x44739c294a),(1667,p 0x739c294a)] [])
theorem t58667_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,0,0,6,4] [8] [] t58667 = true := by
  decide +kernel
def t58666 : CertTree := (.branch false t95997 [(2,t95998),(5,t95999),(6,t96000)])
theorem t58666_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,0,8,6,4] [] [] t58666 = true := by
  dsimp only [t58666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95997_ok,t95998_ok,t95999_ok,t96000_ok]
  decide +kernel
def t58665 : CertTree := (.branch false t95993 [(2,t95994),(5,t95995),(7,t95996)])
theorem t58665_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,8,0,6,4] [] [] t58665 = true := by
  dsimp only [t58665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95993_ok,t95994_ok,t95995_ok,t95996_ok]
  decide +kernel
def t58664 : CertTree := (.branch false t95989 [(2,t95990),(6,t95991),(7,t95992)])
theorem t58664_ok : checkTreeNode 11 72 9 [2,1,0,5,7,8,0,0,6,4] [] [] t58664 = true := by
  dsimp only [t58664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95989_ok,t95990_ok,t95991_ok,t95992_ok]
  decide +kernel
def t58663 : CertTree := (.dual 2 [(1,p 0x2639ce),(1,p 0x39ce)] [])
theorem t58663_ok : checkTreeNode 11 72 9 [2,1,8,5,7,0,0,0,6,4] [] [] t58663 = true := by
  decide +kernel
def t58662 : CertTree := (.dual 10002 [(1667,p 0x5533c6314318824418820c2),(1666,p 0x89e318c),(1667,p 0x1e318c)] [])
theorem t58662_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,0,0,6,4] [8] [] t58662 = true := by
  decide +kernel
def t58661 : CertTree := (.branch false t95985 [(2,t95986),(4,t95987),(5,t95988)])
theorem t58661_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,8,6,7,4] [] [] t58661 = true := by
  dsimp only [t58661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95985_ok,t95986_ok,t95987_ok,t95988_ok]
  decide +kernel
def t58660 : CertTree := (.branch false t95981 [(2,t95982),(4,t95983),(6,t95984)])
theorem t58660_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,0,6,7,4] [] [] t58660 = true := by
  dsimp only [t58660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95981_ok,t95982_ok,t95983_ok,t95984_ok]
  decide +kernel
def t58659 : CertTree := (.conflictDup 3 5 7 9)
theorem t58659_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,0,6,7,4] [] [] t58659 = true := by
  decide +kernel
def t58658 : CertTree := (.conflictDup 0 3 8 10)
theorem t58658_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,0,6,7,4] [] [] t58658 = true := by
  decide +kernel
def t58657 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t58657_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,0,6,7,4] [8] [] t58657 = true := by
  decide +kernel
def t58656 : CertTree := (.branch false t95977 [(2,t95978),(4,t95979),(5,t95980)])
theorem t58656_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,7,6,8,4] [] [] t58656 = true := by
  dsimp only [t58656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95977_ok,t95978_ok,t95979_ok,t95980_ok]
  decide +kernel
def t58655 : CertTree := (.branch false t95973 [(2,t95974),(4,t95975),(8,t95976)])
theorem t58655_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,7,6,0,4] [] [] t58655 = true := by
  dsimp only [t58655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95973_ok,t95974_ok,t95975_ok,t95976_ok]
  decide +kernel
def t58654 : CertTree := (.conflictDup 3 5 6 8)
theorem t58654_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,7,6,0,4] [] [] t58654 = true := by
  decide +kernel
def t58653 : CertTree := (.conflictDup 2 4 6 8)
theorem t58653_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,7,6,0,4] [] [] t58653 = true := by
  decide +kernel
def t58652 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t58652_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,7,6,0,4] [8] [] t58652 = true := by
  decide +kernel
def t58651 : CertTree := (.branch false t95969 [(2,t95970),(4,t95971),(6,t95972)])
theorem t58651_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,0,6,8,4] [] [] t58651 = true := by
  dsimp only [t58651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95969_ok,t95970_ok,t95971_ok,t95972_ok]
  decide +kernel
def t58650 : CertTree := (.branch false t95965 [(2,t95966),(4,t95967),(8,t95968)])
theorem t58650_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,8,6,0,4] [] [] t58650 = true := by
  dsimp only [t58650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95965_ok,t95966_ok,t95967_ok,t95968_ok]
  decide +kernel
def t58649 : CertTree := (.branch false t95961 [(2,t95962),(6,t95963),(8,t95964)])
theorem t58649_ok : checkTreeNode 11 72 9 [2,1,0,5,8,7,0,6,0,4] [] [] t58649 = true := by
  dsimp only [t58649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95961_ok,t95962_ok,t95963_ok,t95964_ok]
  decide +kernel
def t58648 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t58648_ok : checkTreeNode 11 72 9 [2,1,8,5,0,7,0,6,0,4] [] [] t58648 = true := by
  decide +kernel
def t58647 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t58647_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,0,6,0,4] [8] [] t58647 = true := by
  decide +kernel
def t58646 : CertTree := (.conflictDup 3 5 8 10)
theorem t58646_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,0,6,8,4] [] [] t58646 = true := by
  decide +kernel
def t58645 : CertTree := (.branch false t95957 [(2,t95958),(5,t95959),(8,t95960)])
theorem t58645_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,8,6,0,4] [] [] t58645 = true := by
  dsimp only [t58645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95957_ok,t95958_ok,t95959_ok,t95960_ok]
  decide +kernel
def t58644 : CertTree := (.branch false t95953 [(2,t95954),(6,t95955),(8,t95956)])
theorem t58644_ok : checkTreeNode 11 72 9 [2,1,0,5,7,8,0,6,0,4] [] [] t58644 = true := by
  dsimp only [t58644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95953_ok,t95954_ok,t95955_ok,t95956_ok]
  decide +kernel
def t58643 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t58643_ok : checkTreeNode 11 72 9 [2,1,8,5,7,0,0,6,0,4] [] [] t58643 = true := by
  decide +kernel
def t58642 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t58642_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,0,6,0,4] [8] [] t58642 = true := by
  decide +kernel
def t58641 : CertTree := (.branch false t95949 [(2,t95950),(4,t95951),(5,t95952)])
theorem t58641_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,6,8,7,4] [] [] t58641 = true := by
  dsimp only [t58641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95949_ok,t95950_ok,t95951_ok,t95952_ok]
  decide +kernel
def t58640 : CertTree := (.branch false t95945 [(2,t95946),(4,t95947),(7,t95948)])
theorem t58640_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,6,0,7,4] [] [] t58640 = true := by
  dsimp only [t58640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95945_ok,t95946_ok,t95947_ok,t95948_ok]
  decide +kernel
def t58639 : CertTree := (.branch false t95941 [(2,t95942),(5,t95943),(7,t95944)])
theorem t58639_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,6,0,7,4] [] [] t58639 = true := by
  dsimp only [t58639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95941_ok,t95942_ok,t95943_ok,t95944_ok]
  decide +kernel
def t58638 : CertTree := (.conflictDup 0 3 8 10)
theorem t58638_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,6,0,7,4] [] [] t58638 = true := by
  decide +kernel
def t58637 : CertTree := (.dual 10002 [(1667,p 0x54941c79a314824418820c2),(1666,p 0x21081a294a),(1667,p 0x1a294a)] [])
theorem t58637_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,6,0,7,4] [8] [] t58637 = true := by
  decide +kernel
def t58636 : CertTree := (.branch false t95937 [(2,t95938),(4,t95939),(5,t95940)])
theorem t58636_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,6,7,8,4] [] [] t58636 = true := by
  dsimp only [t58636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95937_ok,t95938_ok,t95939_ok,t95940_ok]
  decide +kernel
def t58635 : CertTree := (.branch false t95933 [(2,t95934),(4,t95935),(8,t95936)])
theorem t58635_ok : checkTreeNode 11 72 9 [2,1,0,5,0,8,6,7,0,4] [] [] t58635 = true := by
  dsimp only [t58635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95933_ok,t95934_ok,t95935_ok,t95936_ok]
  decide +kernel
def t58634 : CertTree := (.conflictDup 3 5 6 8)
theorem t58634_ok : checkTreeNode 11 72 9 [2,1,0,5,8,0,6,7,0,4] [] [] t58634 = true := by
  decide +kernel
def t58633 : CertTree := (.conflictDup 2 4 6 8)
theorem t58633_ok : checkTreeNode 11 72 9 [2,1,8,5,0,0,6,7,0,4] [] [] t58633 = true := by
  decide +kernel
def t58632 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t58632_ok : checkTreeNode 11 72 9 [2,1,0,5,0,0,6,7,0,4] [8] [] t58632 = true := by
  decide +kernel
def t58631 : CertTree := (.branch false t95929 [(2,t95930),(4,t95931),(7,t95932)])
theorem t58631_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,6,0,8,4] [] [] t58631 = true := by
  dsimp only [t58631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95929_ok,t95930_ok,t95931_ok,t95932_ok]
  decide +kernel
def t58630 : CertTree := (.branch false t95925 [(2,t95926),(4,t95927),(8,t95928)])
theorem t58630_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,6,8,0,4] [] [] t58630 = true := by
  dsimp only [t58630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95925_ok,t95926_ok,t95927_ok,t95928_ok]
  decide +kernel
def t58629 : CertTree := (.conflictDup 3 5 5 7)
theorem t58629_ok : checkTreeNode 11 72 9 [2,1,0,5,8,7,6,0,0,4] [] [] t58629 = true := by
  decide +kernel
def t58628 : CertTree := (.conflictDup 2 4 5 7)
theorem t58628_ok : checkTreeNode 11 72 9 [2,1,8,5,0,7,6,0,0,4] [] [] t58628 = true := by
  decide +kernel
def t58627 : CertTree := (.dual 6 [(1,p 0xaaa4a0e21061e394824418820c2)] [])
theorem t58627_ok : checkTreeNode 11 72 9 [2,1,0,5,0,7,6,0,0,4] [8] [] t58627 = true := by
  decide +kernel
def t58626 : CertTree := (.conflictDup 3 5 8 10)
theorem t58626_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,6,0,8,4] [] [] t58626 = true := by
  decide +kernel
def t58625 : CertTree := (.branch false t95921 [(2,t95922),(5,t95923),(8,t95924)])
theorem t58625_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,6,8,0,4] [] [] t58625 = true := by
  dsimp only [t58625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95921_ok,t95922_ok,t95923_ok,t95924_ok]
  decide +kernel
def t58624 : CertTree := (.branch false t95917 [(2,t95918),(7,t95919),(8,t95920)])
theorem t58624_ok : checkTreeNode 11 72 9 [2,1,0,5,7,8,6,0,0,4] [] [] t58624 = true := by
  dsimp only [t58624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95917_ok,t95918_ok,t95919_ok,t95920_ok]
  decide +kernel
def t58623 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188),(833,p 0x4a52)] [])
theorem t58623_ok : checkTreeNode 11 72 9 [2,1,8,5,7,0,6,0,0,4] [] [] t58623 = true := by
  decide +kernel
def t58622 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t58622_ok : checkTreeNode 11 72 9 [2,1,0,5,7,0,6,0,0,4] [8] [] t58622 = true := by
  decide +kernel
def t29945 : CertTree := (.branch false t58677 [(2,t58678),(4,t58679),(5,t58680),(6,t58681)])
theorem t29945_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,0,7,6,4] [] [] t29945 = true := by
  dsimp only [t29945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58677_ok,t58678_ok,t58679_ok,t58680_ok,t58681_ok]
  decide +kernel
def t29944 : CertTree := (.branch false t58672 [(2,t58673),(4,t58674),(5,t58675),(7,t58676)])
theorem t29944_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,7,0,6,4] [] [] t29944 = true := by
  dsimp only [t29944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58672_ok,t58673_ok,t58674_ok,t58675_ok,t58676_ok]
  decide +kernel
def t29943 : CertTree := (.branch false t58667 [(2,t58668),(4,t58669),(6,t58670),(7,t58671)])
theorem t29943_ok : checkTreeNode 11 72 8 [2,1,0,5,0,7,0,0,6,4] [] [] t29943 = true := by
  dsimp only [t29943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58667_ok,t58668_ok,t58669_ok,t58670_ok,t58671_ok]
  decide +kernel
def t29942 : CertTree := (.branch false t58662 [(2,t58663),(5,t58664),(6,t58665),(7,t58666)])
theorem t29942_ok : checkTreeNode 11 72 8 [2,1,0,5,7,0,0,0,6,4] [] [] t29942 = true := by
  dsimp only [t29942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58662_ok,t58663_ok,t58664_ok,t58665_ok,t58666_ok]
  decide +kernel
def t29941 : CertTree := (.conflictDup 0 3 8 10)
theorem t29941_ok : checkTreeNode 11 72 8 [2,1,7,5,0,0,0,0,6,4] [] [] t29941 = true := by
  decide +kernel
def t29940 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t29940_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,0,0,6,4] [7] [] t29940 = true := by
  decide +kernel
def t29939 : CertTree := (.branch false t58657 [(2,t58658),(4,t58659),(5,t58660),(6,t58661)])
theorem t29939_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,0,6,7,4] [] [] t29939 = true := by
  dsimp only [t29939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58657_ok,t58658_ok,t58659_ok,t58660_ok,t58661_ok]
  decide +kernel
def t29938 : CertTree := (.branch false t58652 [(2,t58653),(4,t58654),(5,t58655),(8,t58656)])
theorem t29938_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,7,6,0,4] [] [] t29938 = true := by
  dsimp only [t29938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58652_ok,t58653_ok,t58654_ok,t58655_ok,t58656_ok]
  decide +kernel
def t29937 : CertTree := (.branch false t58647 [(2,t58648),(4,t58649),(6,t58650),(8,t58651)])
theorem t29937_ok : checkTreeNode 11 72 8 [2,1,0,5,0,7,0,6,0,4] [] [] t29937 = true := by
  dsimp only [t29937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58647_ok,t58648_ok,t58649_ok,t58650_ok,t58651_ok]
  decide +kernel
def t29936 : CertTree := (.branch false t58642 [(2,t58643),(5,t58644),(6,t58645),(8,t58646)])
theorem t29936_ok : checkTreeNode 11 72 8 [2,1,0,5,7,0,0,6,0,4] [] [] t29936 = true := by
  dsimp only [t29936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58642_ok,t58643_ok,t58644_ok,t58645_ok,t58646_ok]
  decide +kernel
def t29935 : CertTree := (.dual 10001 [(1667,p 0x2a52504513462902946),(833,p 0x152928227962948)] [])
theorem t29935_ok : checkTreeNode 11 72 8 [2,1,7,5,0,0,0,6,0,4] [] [] t29935 = true := by
  decide +kernel
def t29934 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t29934_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,0,6,0,4] [7] [] t29934 = true := by
  decide +kernel
def t29933 : CertTree := (.branch false t58637 [(2,t58638),(4,t58639),(5,t58640),(7,t58641)])
theorem t29933_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,6,0,7,4] [] [] t29933 = true := by
  dsimp only [t29933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58637_ok,t58638_ok,t58639_ok,t58640_ok,t58641_ok]
  decide +kernel
def t29932 : CertTree := (.branch false t58632 [(2,t58633),(4,t58634),(5,t58635),(8,t58636)])
theorem t29932_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,6,7,0,4] [] [] t29932 = true := by
  dsimp only [t29932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58632_ok,t58633_ok,t58634_ok,t58635_ok,t58636_ok]
  decide +kernel
def t29931 : CertTree := (.branch false t58627 [(2,t58628),(4,t58629),(7,t58630),(8,t58631)])
theorem t29931_ok : checkTreeNode 11 72 8 [2,1,0,5,0,7,6,0,0,4] [] [] t29931 = true := by
  dsimp only [t29931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58627_ok,t58628_ok,t58629_ok,t58630_ok,t58631_ok]
  decide +kernel
def t29930 : CertTree := (.branch false t58622 [(2,t58623),(5,t58624),(7,t58625),(8,t58626)])
theorem t29930_ok : checkTreeNode 11 72 8 [2,1,0,5,7,0,6,0,0,4] [] [] t29930 = true := by
  dsimp only [t29930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58622_ok,t58623_ok,t58624_ok,t58625_ok,t58626_ok]
  decide +kernel
def t29929 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t29929_ok : checkTreeNode 11 72 8 [2,1,7,5,0,0,6,0,0,4] [] [] t29929 = true := by
  decide +kernel
def t29928 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t29928_ok : checkTreeNode 11 72 8 [2,1,0,5,0,0,6,0,0,4] [7] [] t29928 = true := by
  decide +kernel
def t12348 : CertTree := (.dual 1 [(1,p 0x4d13c63182108)] [])
theorem t12348_ok : checkTreeNode 11 72 7 [2,1,6,0,5,0,0,0,0,4] [] [] t12348 = true := by
  decide +kernel
def t12347 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f34518828c2),(2,p 0x2aaaa88e628d2c418820c2),(2,p 0x2aa9e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t12347_ok : checkTreeNode 11 72 7 [2,1,0,0,5,0,0,0,0,4] [6] [] t12347 = true := by
  decide +kernel
def t12346 : CertTree := (.branch false t29940 [(2,t29941),(4,t29942),(5,t29943),(6,t29944),(7,t29945)])
theorem t12346_ok : checkTreeNode 11 72 7 [2,1,0,5,0,0,0,0,6,4] [] [] t12346 = true := by
  dsimp only [t12346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29940_ok,t29941_ok,t29942_ok,t29943_ok,t29944_ok,t29945_ok]
  decide +kernel
def t12345 : CertTree := (.branch false t29934 [(2,t29935),(4,t29936),(5,t29937),(6,t29938),(8,t29939)])
theorem t12345_ok : checkTreeNode 11 72 7 [2,1,0,5,0,0,0,6,0,4] [] [] t12345 = true := by
  dsimp only [t12345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29934_ok,t29935_ok,t29936_ok,t29937_ok,t29938_ok,t29939_ok]
  decide +kernel
def t12344 : CertTree := (.branch false t29928 [(2,t29929),(4,t29930),(5,t29931),(7,t29932),(8,t29933)])
theorem t12344_ok : checkTreeNode 11 72 7 [2,1,0,5,0,0,6,0,0,4] [] [] t12344 = true := by
  dsimp only [t12344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29928_ok,t29929_ok,t29930_ok,t29931_ok,t29932_ok,t29933_ok]
  decide +kernel
end Pure11L72
