import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225190 : CertTree := (.conflictDup 2 4 7 9)
theorem t225190_ok : checkTreeNode 11 72 15 [3,8,14,1,9,7,5,13,2,4] [] [] t225190 = true := by
  decide +kernel
def t225189 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225189_ok : checkTreeNode 11 72 15 [3,8,0,1,9,7,5,13,2,4] [14] [] t225189 = true := by
  decide +kernel
def t218830 : CertTree := (.branch false t225189 [(2,t225190)])
theorem t218830_ok : checkTreeNode 11 72 14 [3,8,0,1,9,7,5,13,2,4] [] [] t218830 = true := by
  dsimp only [t218830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225189_ok,t225190_ok]
  decide +kernel
def t218829 : CertTree := (.conflictDup 1 3 4 7)
theorem t218829_ok : checkTreeNode 11 72 14 [3,8,13,1,9,7,5,0,2,4] [] [] t218829 = true := by
  decide +kernel
def t218828 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218828_ok : checkTreeNode 11 72 14 [3,8,0,1,9,7,5,0,2,4] [13] [] t218828 = true := by
  decide +kernel
def t218827 : CertTree := (.conflictDup 0 3 6 9)
theorem t218827_ok : checkTreeNode 11 72 14 [3,8,9,1,0,7,5,13,2,4] [] [] t218827 = true := by
  decide +kernel
def t218826 : CertTree := (.conflictDup 0 3 4 6)
theorem t218826_ok : checkTreeNode 11 72 14 [3,8,9,1,13,7,5,0,2,4] [] [] t218826 = true := by
  decide +kernel
def t218825 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218825_ok : checkTreeNode 11 72 14 [3,8,9,1,0,7,5,0,2,4] [13] [] t218825 = true := by
  decide +kernel
def t204870 : CertTree := (.branch false t218828 [(2,t218829),(7,t218830)])
theorem t204870_ok : checkTreeNode 11 72 13 [3,8,0,1,9,7,5,0,2,4] [] [] t204870 = true := by
  dsimp only [t204870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218828_ok,t218829_ok,t218830_ok]
  decide +kernel
def t204869 : CertTree := (.branch false t218825 [(4,t218826),(7,t218827)])
theorem t204869_ok : checkTreeNode 11 72 13 [3,8,9,1,0,7,5,0,2,4] [] [] t204869 = true := by
  dsimp only [t204869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218825_ok,t218826_ok,t218827_ok]
  decide +kernel
def t204868 : CertTree := (.conflictDup 3 6 6 10)
theorem t204868_ok : checkTreeNode 11 72 13 [3,10,0,1,7,12,5,9,2,4] [] [] t204868 = true := by
  decide +kernel
def t204867 : CertTree := (.conflictDup 2 5 6 10)
theorem t204867_ok : checkTreeNode 11 72 13 [3,10,12,1,7,0,5,9,2,4] [] [] t204867 = true := by
  decide +kernel
def t204866 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204866_ok : checkTreeNode 11 72 13 [3,10,0,1,7,0,5,9,2,4] [12] [] t204866 = true := by
  decide +kernel
def t204865 : CertTree := (.conflictDup 5 7 7 10)
theorem t204865_ok : checkTreeNode 11 72 13 [3,7,0,1,8,12,5,11,2,4] [] [] t204865 = true := by
  decide +kernel
def t204864 : CertTree := (.conflictDup 2 4 7 9)
theorem t204864_ok : checkTreeNode 11 72 13 [3,7,12,1,8,0,5,11,2,4] [] [] t204864 = true := by
  decide +kernel
def t204863 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204863_ok : checkTreeNode 11 72 13 [3,7,0,1,8,0,5,11,2,4] [12] [] t204863 = true := by
  decide +kernel
def t204862 : CertTree := (.conflictDup 4 6 6 9)
theorem t204862_ok : checkTreeNode 11 72 13 [3,7,0,1,8,11,5,12,2,4] [] [] t204862 = true := by
  decide +kernel
def t204861 : CertTree := (.conflictDup 1 3 4 6)
theorem t204861_ok : checkTreeNode 11 72 13 [3,7,12,1,8,11,5,0,2,4] [] [] t204861 = true := by
  decide +kernel
def t204860 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204860_ok : checkTreeNode 11 72 13 [3,7,0,1,8,11,5,0,2,4] [12] [] t204860 = true := by
  decide +kernel
def t179702 : CertTree := (.conflictDup 0 2 7 9)
theorem t179702_ok : checkTreeNode 11 72 12 [3,10,0,1,8,7,5,11,2,4] [] [] t179702 = true := by
  decide +kernel
def t179701 : CertTree := (.conflictDup 2 4 5 7)
theorem t179701_ok : checkTreeNode 11 72 12 [3,10,11,1,8,7,5,0,2,4] [] [] t179701 = true := by
  decide +kernel
def t179700 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179700_ok : checkTreeNode 11 72 12 [3,10,0,1,8,7,5,0,2,4] [11] [] t179700 = true := by
  decide +kernel
def t179699 : CertTree := (.conflictDup 0 2 7 9)
theorem t179699_ok : checkTreeNode 11 72 12 [3,10,8,1,0,7,5,11,2,4] [] [] t179699 = true := by
  decide +kernel
def t179698 : CertTree := (.conflictDup 3 5 5 7)
theorem t179698_ok : checkTreeNode 11 72 12 [3,10,8,1,11,7,5,0,2,4] [] [] t179698 = true := by
  decide +kernel
def t179697 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t179697_ok : checkTreeNode 11 72 12 [3,10,8,1,0,7,5,0,2,4] [11] [] t179697 = true := by
  decide +kernel
def t179696 : CertTree := (.advance 5 7 t204870)
theorem t179696_ok : checkTreeNode 11 72 12 [3,8,0,1,9,7,5,0,2,4] [] [] t179696 = true := by
  dsimp only [t179696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204870_ok]
  decide +kernel
def t179695 : CertTree := (.advance 5 7 t204869)
theorem t179695_ok : checkTreeNode 11 72 12 [3,8,9,1,0,7,5,0,2,4] [] [] t179695 = true := by
  dsimp only [t179695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204869_ok]
  decide +kernel
def t179694 : CertTree := (.branch false t204866 [(2,t204867),(5,t204868)])
theorem t179694_ok : checkTreeNode 11 72 12 [3,10,0,1,7,0,5,9,2,4] [] [] t179694 = true := by
  dsimp only [t179694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204866_ok,t204867_ok,t204868_ok]
  decide +kernel
def t179693 : CertTree := (.conflictDup 3 6 7 10)
theorem t179693_ok : checkTreeNode 11 72 12 [3,10,0,1,7,9,5,11,2,4] [] [] t179693 = true := by
  decide +kernel
def t179692 : CertTree := (.conflictDup 1 3 4 7)
theorem t179692_ok : checkTreeNode 11 72 12 [3,10,11,1,7,9,5,0,2,4] [] [] t179692 = true := by
  decide +kernel
def t179691 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179691_ok : checkTreeNode 11 72 12 [3,10,0,1,7,9,5,0,2,4] [11] [] t179691 = true := by
  decide +kernel
def t179690 : CertTree := (.conflictDup 2 5 7 10)
theorem t179690_ok : checkTreeNode 11 72 12 [3,0,9,1,7,0,5,11,2,4] [] [] t179690 = true := by
  decide +kernel
def t179689 : CertTree := (.dual 9999 [(667,p 0x2a520e2506162082),(666,p 0x2a520e2106122082),(1334,p 0x1084)] [])
theorem t179689_ok : checkTreeNode 11 72 12 [3,0,9,1,7,11,5,0,2,4] [] [] t179689 = true := by
  decide +kernel
def t179688 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t179688_ok : checkTreeNode 11 72 12 [3,11,9,1,7,0,5,0,2,4] [] [] t179688 = true := by
  decide +kernel
def t179687 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t179687_ok : checkTreeNode 11 72 12 [3,0,9,1,7,0,5,0,2,4] [11] [] t179687 = true := by
  decide +kernel
def t179686 : CertTree := (.conflictDup 4 6 7 10)
theorem t179686_ok : checkTreeNode 11 72 12 [3,9,0,1,7,10,5,11,2,4] [] [] t179686 = true := by
  decide +kernel
def t179685 : CertTree := (.conflictDup 0 3 3 7)
theorem t179685_ok : checkTreeNode 11 72 12 [3,9,11,1,7,10,5,0,2,4] [] [] t179685 = true := by
  decide +kernel
def t179684 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179684_ok : checkTreeNode 11 72 12 [3,9,0,1,7,10,5,0,2,4] [11] [] t179684 = true := by
  decide +kernel
def t179683 : CertTree := (.conflictDup 1 3 7 10)
theorem t179683_ok : checkTreeNode 11 72 12 [3,10,7,1,0,9,5,11,2,4] [] [] t179683 = true := by
  decide +kernel
def t179682 : CertTree := (.conflictDup 0 3 4 6)
theorem t179682_ok : checkTreeNode 11 72 12 [3,10,7,1,11,9,5,0,2,4] [] [] t179682 = true := by
  decide +kernel
def t179681 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t179681_ok : checkTreeNode 11 72 12 [3,10,7,1,0,9,5,0,2,4] [11] [] t179681 = true := by
  decide +kernel
def t179680 : CertTree := (.conflictDup 2 5 7 10)
theorem t179680_ok : checkTreeNode 11 72 12 [3,0,7,1,9,0,5,11,2,4] [] [] t179680 = true := by
  decide +kernel
def t179679 : CertTree := (.dual 9999 [(667,p 0x2a520e2506162082),(666,p 0x2a520e2106122082),(1334,p 0x1084)] [])
theorem t179679_ok : checkTreeNode 11 72 12 [3,0,7,1,9,11,5,0,2,4] [] [] t179679 = true := by
  decide +kernel
def t179678 : CertTree := (.dual 10002 [(1111,p 0x54a41c78e62873103186),(556,p 0x2a520e3c63143188)] [])
theorem t179678_ok : checkTreeNode 11 72 12 [3,11,7,1,9,0,5,0,2,4] [] [] t179678 = true := by
  decide +kernel
def t179677 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t179677_ok : checkTreeNode 11 72 12 [3,0,7,1,9,0,5,0,2,4] [11] [] t179677 = true := by
  decide +kernel
def t179676 : CertTree := (.conflictDup 1 4 7 10)
theorem t179676_ok : checkTreeNode 11 72 12 [3,9,7,1,0,10,5,11,2,4] [] [] t179676 = true := by
  decide +kernel
def t179675 : CertTree := (.conflictDup 0 2 3 5)
theorem t179675_ok : checkTreeNode 11 72 12 [3,9,7,1,11,10,5,0,2,4] [] [] t179675 = true := by
  decide +kernel
def t179674 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t179674_ok : checkTreeNode 11 72 12 [3,9,7,1,0,10,5,0,2,4] [11] [] t179674 = true := by
  decide +kernel
def t179673 : CertTree := (.branch false t204863 [(2,t204864),(5,t204865)])
theorem t179673_ok : checkTreeNode 11 72 12 [3,7,0,1,8,0,5,11,2,4] [] [] t179673 = true := by
  dsimp only [t179673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204863_ok,t204864_ok,t204865_ok]
  decide +kernel
def t179672 : CertTree := (.branch false t204860 [(2,t204861),(7,t204862)])
theorem t179672_ok : checkTreeNode 11 72 12 [3,7,0,1,8,11,5,0,2,4] [] [] t179672 = true := by
  dsimp only [t179672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204860_ok,t204861_ok,t204862_ok]
  decide +kernel
def t179671 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t179671_ok : checkTreeNode 11 72 12 [3,7,11,1,8,0,5,0,2,4] [] [] t179671 = true := by
  decide +kernel
def t179670 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t179670_ok : checkTreeNode 11 72 12 [3,7,0,1,8,0,5,0,2,4] [11] [] t179670 = true := by
  decide +kernel
def t179669 : CertTree := (.conflictDup 0 3 6 9)
theorem t179669_ok : checkTreeNode 11 72 12 [3,7,8,1,0,0,5,11,2,4] [] [] t179669 = true := by
  decide +kernel
def t179668 : CertTree := (.conflictDup 1 4 5 7)
theorem t179668_ok : checkTreeNode 11 72 12 [3,7,8,1,0,11,5,0,2,4] [] [] t179668 = true := by
  decide +kernel
def t179667 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t179667_ok : checkTreeNode 11 72 12 [3,7,8,1,11,0,5,0,2,4] [] [] t179667 = true := by
  decide +kernel
def t179666 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t179666_ok : checkTreeNode 11 72 12 [3,7,8,1,0,0,5,0,2,4] [11] [] t179666 = true := by
  decide +kernel
def t145964 : CertTree := (.dual 2 [(1,p 0x2c529020c6)] [])
theorem t145964_ok : checkTreeNode 11 72 11 [3,9,0,1,0,8,10,5,2,4] [] [] t145964 = true := by
  decide +kernel
def t145963 : CertTree := (.conflictDup 3 5 7 10)
theorem t145963_ok : checkTreeNode 11 72 11 [3,9,0,1,10,8,0,5,2,4] [] [] t145963 = true := by
  decide +kernel
def t145962 : CertTree := (.conflictDup 2 4 7 10)
theorem t145962_ok : checkTreeNode 11 72 11 [3,9,10,1,0,8,0,5,2,4] [] [] t145962 = true := by
  decide +kernel
def t145961 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145961_ok : checkTreeNode 11 72 11 [3,9,0,1,0,8,0,5,2,4] [10] [] t145961 = true := by
  decide +kernel
def t145960 : CertTree := (.conflictDup 3 6 7 10)
theorem t145960_ok : checkTreeNode 11 72 11 [3,0,0,1,8,7,5,10,2,4] [] [] t145960 = true := by
  decide +kernel
def t145959 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t145959_ok : checkTreeNode 11 72 11 [3,0,10,1,8,7,5,0,2,4] [] [] t145959 = true := by
  decide +kernel
def t145958 : CertTree := (.branch false t179700 [(2,t179701),(7,t179702)])
theorem t145958_ok : checkTreeNode 11 72 11 [3,10,0,1,8,7,5,0,2,4] [] [] t145958 = true := by
  dsimp only [t145958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179700_ok,t179701_ok,t179702_ok]
  decide +kernel
def t145957 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t145957_ok : checkTreeNode 11 72 11 [3,0,0,1,8,7,5,0,2,4] [10] [] t145957 = true := by
  decide +kernel
def t145956 : CertTree := (.conflictDup 5 7 7 9)
theorem t145956_ok : checkTreeNode 11 72 11 [3,0,8,1,0,7,5,10,2,4] [] [] t145956 = true := by
  decide +kernel
def t145955 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t145955_ok : checkTreeNode 11 72 11 [3,0,8,1,10,7,5,0,2,4] [] [] t145955 = true := by
  decide +kernel
def t145954 : CertTree := (.branch false t179697 [(4,t179698),(7,t179699)])
theorem t145954_ok : checkTreeNode 11 72 11 [3,10,8,1,0,7,5,0,2,4] [] [] t145954 = true := by
  dsimp only [t145954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179697_ok,t179698_ok,t179699_ok]
  decide +kernel
def t145953 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145953_ok : checkTreeNode 11 72 11 [3,0,8,1,0,7,5,0,2,4] [10] [] t145953 = true := by
  decide +kernel
def t145952 : CertTree := (.advance 0 2 t179696)
theorem t145952_ok : checkTreeNode 11 72 11 [3,8,0,1,9,7,5,0,2,4] [] [] t145952 = true := by
  dsimp only [t145952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179696_ok]
  decide +kernel
def t145951 : CertTree := (.advance 0 2 t179695)
theorem t145951_ok : checkTreeNode 11 72 11 [3,8,9,1,0,7,5,0,2,4] [] [] t145951 = true := by
  dsimp only [t145951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179695_ok]
  decide +kernel
def t145950 : CertTree := (.conflictDup 5 7 7 10)
theorem t145950_ok : checkTreeNode 11 72 11 [3,0,0,1,7,10,5,9,2,4] [] [] t145950 = true := by
  decide +kernel
def t145949 : CertTree := (.conflictDup 2 4 7 9)
theorem t145949_ok : checkTreeNode 11 72 11 [3,0,10,1,7,0,5,9,2,4] [] [] t145949 = true := by
  decide +kernel
def t145948 : CertTree := (.advance 7 9 t179694)
theorem t145948_ok : checkTreeNode 11 72 11 [3,10,0,1,7,0,5,9,2,4] [] [] t145948 = true := by
  dsimp only [t145948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179694_ok]
  decide +kernel
def t145947 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t145947_ok : checkTreeNode 11 72 11 [3,0,0,1,7,0,5,9,2,4] [10] [] t145947 = true := by
  decide +kernel
def t145946 : CertTree := (.conflictDup 4 6 7 10)
theorem t145946_ok : checkTreeNode 11 72 11 [3,0,0,1,7,9,5,10,2,4] [] [] t145946 = true := by
  decide +kernel
def t145945 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t145945_ok : checkTreeNode 11 72 11 [3,0,10,1,7,9,5,0,2,4] [] [] t145945 = true := by
  decide +kernel
def t145944 : CertTree := (.branch false t179691 [(2,t179692),(7,t179693)])
theorem t145944_ok : checkTreeNode 11 72 11 [3,10,0,1,7,9,5,0,2,4] [] [] t145944 = true := by
  dsimp only [t145944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179691_ok,t179692_ok,t179693_ok]
  decide +kernel
def t145943 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t145943_ok : checkTreeNode 11 72 11 [3,0,0,1,7,9,5,0,2,4] [10] [] t145943 = true := by
  decide +kernel
def t145942 : CertTree := (.branch false t179687 [(1,t179688),(5,t179689),(7,t179690)])
theorem t145942_ok : checkTreeNode 11 72 11 [3,0,9,1,7,0,5,0,2,4] [] [] t145942 = true := by
  dsimp only [t145942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179687_ok,t179688_ok,t179689_ok,t179690_ok]
  decide +kernel
def t145941 : CertTree := (.conflictDup 0 2 7 9)
theorem t145941_ok : checkTreeNode 11 72 11 [3,9,0,1,7,0,5,10,2,4] [] [] t145941 = true := by
  decide +kernel
def t145940 : CertTree := (.branch false t179684 [(2,t179685),(7,t179686)])
theorem t145940_ok : checkTreeNode 11 72 11 [3,9,0,1,7,10,5,0,2,4] [] [] t145940 = true := by
  dsimp only [t145940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179684_ok,t179685_ok,t179686_ok]
  decide +kernel
def t145939 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t145939_ok : checkTreeNode 11 72 11 [3,9,10,1,7,0,5,0,2,4] [] [] t145939 = true := by
  decide +kernel
def t145938 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t145938_ok : checkTreeNode 11 72 11 [3,9,0,1,7,0,5,0,2,4] [10] [] t145938 = true := by
  decide +kernel
def t145937 : CertTree := (.dual 10002 [(833,p 0x1e394814a3122082),(834,p 0x1a314814a3122082)] [])
theorem t145937_ok : checkTreeNode 11 72 11 [3,0,7,1,0,9,5,10,2,4] [] [] t145937 = true := by
  decide +kernel
def t145936 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t145936_ok : checkTreeNode 11 72 11 [3,0,7,1,10,9,5,0,2,4] [] [] t145936 = true := by
  decide +kernel
def t145935 : CertTree := (.branch false t179681 [(4,t179682),(7,t179683)])
theorem t145935_ok : checkTreeNode 11 72 11 [3,10,7,1,0,9,5,0,2,4] [] [] t145935 = true := by
  dsimp only [t145935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179681_ok,t179682_ok,t179683_ok]
  decide +kernel
def t145934 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145934_ok : checkTreeNode 11 72 11 [3,0,7,1,0,9,5,0,2,4] [10] [] t145934 = true := by
  decide +kernel
def t145933 : CertTree := (.branch false t179677 [(1,t179678),(5,t179679),(7,t179680)])
theorem t145933_ok : checkTreeNode 11 72 11 [3,0,7,1,9,0,5,0,2,4] [] [] t145933 = true := by
  dsimp only [t145933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179677_ok,t179678_ok,t179679_ok,t179680_ok]
  decide +kernel
def t145932 : CertTree := (.conflictDup 1 3 7 10)
theorem t145932_ok : checkTreeNode 11 72 11 [3,9,7,1,0,0,5,10,2,4] [] [] t145932 = true := by
  decide +kernel
def t145931 : CertTree := (.branch false t179674 [(4,t179675),(7,t179676)])
theorem t145931_ok : checkTreeNode 11 72 11 [3,9,7,1,0,10,5,0,2,4] [] [] t145931 = true := by
  dsimp only [t145931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179674_ok,t179675_ok,t179676_ok]
  decide +kernel
def t145930 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t145930_ok : checkTreeNode 11 72 11 [3,9,7,1,10,0,5,0,2,4] [] [] t145930 = true := by
  decide +kernel
def t145929 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t145929_ok : checkTreeNode 11 72 11 [3,9,7,1,0,0,5,0,2,4] [10] [] t145929 = true := by
  decide +kernel
def t145928 : CertTree := (.branch false t179670 [(2,t179671),(5,t179672),(7,t179673)])
theorem t145928_ok : checkTreeNode 11 72 11 [3,7,0,1,8,0,5,0,2,4] [] [] t145928 = true := by
  dsimp only [t145928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179670_ok,t179671_ok,t179672_ok,t179673_ok]
  decide +kernel
def t145927 : CertTree := (.branch false t179666 [(4,t179667),(5,t179668),(7,t179669)])
theorem t145927_ok : checkTreeNode 11 72 11 [3,7,8,1,0,0,5,0,2,4] [] [] t145927 = true := by
  dsimp only [t145927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179666_ok,t179667_ok,t179668_ok,t179669_ok]
  decide +kernel
def t106852 : CertTree := (.dual 16 [(2,p 0x3c62905922082),(1,p 0x34629048a1082)] [])
theorem t106852_ok : checkTreeNode 11 72 10 [3,0,0,1,0,8,9,5,2,4] [] [] t106852 = true := by
  decide +kernel
def t106851 : CertTree := (.dual 4 [(1,p 0x44739848a1082),(1,p 0x739c48a1082)] [])
theorem t106851_ok : checkTreeNode 11 72 10 [3,0,0,1,9,8,0,5,2,4] [] [] t106851 = true := by
  decide +kernel
def t106850 : CertTree := (.dual 9 [(1,p 0x1524e61a314814a3122082),(1,p 0xe738b14a40a1082),(1,p 0x39ce2c52901084)] [])
theorem t106850_ok : checkTreeNode 11 72 10 [3,0,9,1,0,8,0,5,2,4] [] [] t106850 = true := by
  decide +kernel
def t106849 : CertTree := (.branch false t145961 [(2,t145962),(4,t145963),(6,t145964)])
theorem t106849_ok : checkTreeNode 11 72 10 [3,9,0,1,0,8,0,5,2,4] [] [] t106849 = true := by
  dsimp only [t106849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145961_ok,t145962_ok,t145963_ok,t145964_ok]
  decide +kernel
def t106848 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t106848_ok : checkTreeNode 11 72 10 [3,0,0,1,0,8,0,5,2,4] [9] [] t106848 = true := by
  decide +kernel
def t106847 : CertTree := (.branch false t145957 [(1,t145958),(2,t145959),(7,t145960)])
theorem t106847_ok : checkTreeNode 11 72 10 [3,0,0,1,8,7,5,0,2,4] [] [] t106847 = true := by
  dsimp only [t106847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145957_ok,t145958_ok,t145959_ok,t145960_ok]
  decide +kernel
def t106846 : CertTree := (.branch false t145953 [(1,t145954),(4,t145955),(7,t145956)])
theorem t106846_ok : checkTreeNode 11 72 10 [3,0,8,1,0,7,5,0,2,4] [] [] t106846 = true := by
  dsimp only [t106846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145953_ok,t145954_ok,t145955_ok,t145956_ok]
  decide +kernel
def t106845 : CertTree := (.conflictDup 0 2 7 9)
theorem t106845_ok : checkTreeNode 11 72 10 [3,8,0,1,0,7,5,9,2,4] [] [] t106845 = true := by
  decide +kernel
def t106844 : CertTree := (.advance 3 5 t145952)
theorem t106844_ok : checkTreeNode 11 72 10 [3,8,0,1,9,7,5,0,2,4] [] [] t106844 = true := by
  dsimp only [t106844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145952_ok]
  decide +kernel
def t106843 : CertTree := (.advance 2 4 t145951)
theorem t106843_ok : checkTreeNode 11 72 10 [3,8,9,1,0,7,5,0,2,4] [] [] t106843 = true := by
  dsimp only [t106843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145951_ok]
  decide +kernel
def t106842 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106842_ok : checkTreeNode 11 72 10 [3,8,0,1,0,7,5,0,2,4] [9] [] t106842 = true := by
  decide +kernel
def t106841 : CertTree := (.branch false t145947 [(1,t145948),(2,t145949),(5,t145950)])
theorem t106841_ok : checkTreeNode 11 72 10 [3,0,0,1,7,0,5,9,2,4] [] [] t106841 = true := by
  dsimp only [t106841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145947_ok,t145948_ok,t145949_ok,t145950_ok]
  decide +kernel
def t106840 : CertTree := (.branch false t145943 [(1,t145944),(2,t145945),(7,t145946)])
theorem t106840_ok : checkTreeNode 11 72 10 [3,0,0,1,7,9,5,0,2,4] [] [] t106840 = true := by
  dsimp only [t106840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145943_ok,t145944_ok,t145945_ok,t145946_ok]
  decide +kernel
def t106839 : CertTree := (.advance 2 4 t145942)
theorem t106839_ok : checkTreeNode 11 72 10 [3,0,9,1,7,0,5,0,2,4] [] [] t106839 = true := by
  dsimp only [t106839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145942_ok]
  decide +kernel
def t106838 : CertTree := (.branch false t145938 [(2,t145939),(5,t145940),(7,t145941)])
theorem t106838_ok : checkTreeNode 11 72 10 [3,9,0,1,7,0,5,0,2,4] [] [] t106838 = true := by
  dsimp only [t106838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145938_ok,t145939_ok,t145940_ok,t145941_ok]
  decide +kernel
def t106837 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t106837_ok : checkTreeNode 11 72 10 [3,0,0,1,7,0,5,0,2,4] [9] [] t106837 = true := by
  decide +kernel
def t106836 : CertTree := (.dual 6 [(1,p 0x89e314814a3122082)] [])
theorem t106836_ok : checkTreeNode 11 72 10 [3,0,7,1,0,0,5,9,2,4] [] [] t106836 = true := by
  decide +kernel
def t106835 : CertTree := (.branch false t145934 [(1,t145935),(4,t145936),(7,t145937)])
theorem t106835_ok : checkTreeNode 11 72 10 [3,0,7,1,0,9,5,0,2,4] [] [] t106835 = true := by
  dsimp only [t106835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145934_ok,t145935_ok,t145936_ok,t145937_ok]
  decide +kernel
def t106834 : CertTree := (.advance 3 5 t145933)
theorem t106834_ok : checkTreeNode 11 72 10 [3,0,7,1,9,0,5,0,2,4] [] [] t106834 = true := by
  dsimp only [t106834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145933_ok]
  decide +kernel
def t106833 : CertTree := (.branch false t145929 [(4,t145930),(5,t145931),(7,t145932)])
theorem t106833_ok : checkTreeNode 11 72 10 [3,9,7,1,0,0,5,0,2,4] [] [] t106833 = true := by
  dsimp only [t106833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145929_ok,t145930_ok,t145931_ok,t145932_ok]
  decide +kernel
def t106832 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t106832_ok : checkTreeNode 11 72 10 [3,0,7,1,0,0,5,0,2,4] [9] [] t106832 = true := by
  decide +kernel
def t106831 : CertTree := (.dual 9998 [(1034,p 0x1e39482c418820c2),(345,p 0x1a314824418820c2),(345,p 0x34629020c6)] [])
theorem t106831_ok : checkTreeNode 11 72 10 [3,7,0,1,0,8,5,9,2,4] [] [] t106831 = true := by
  decide +kernel
def t106830 : CertTree := (.conflictDup 0 2 3 5)
theorem t106830_ok : checkTreeNode 11 72 10 [3,7,0,1,9,8,5,0,2,4] [] [] t106830 = true := by
  decide +kernel
def t106829 : CertTree := (.conflictDup 0 2 2 4)
theorem t106829_ok : checkTreeNode 11 72 10 [3,7,9,1,0,8,5,0,2,4] [] [] t106829 = true := by
  decide +kernel
def t106828 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106828_ok : checkTreeNode 11 72 10 [3,7,0,1,0,8,5,0,2,4] [9] [] t106828 = true := by
  decide +kernel
def t106827 : CertTree := (.advance 0 2 t145928)
theorem t106827_ok : checkTreeNode 11 72 10 [3,7,0,1,8,0,5,0,2,4] [] [] t106827 = true := by
  dsimp only [t106827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145928_ok]
  decide +kernel
def t106826 : CertTree := (.advance 0 2 t145927)
theorem t106826_ok : checkTreeNode 11 72 10 [3,7,8,1,0,0,5,0,2,4] [] [] t106826 = true := by
  dsimp only [t106826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145927_ok]
  decide +kernel
def t67530 : CertTree := (.dual 2 [(1,p 0xd2c529048a1082)] [])
theorem t67530_ok : checkTreeNode 11 72 9 [3,0,0,1,0,0,8,5,2,4] [] [] t67530 = true := by
  decide +kernel
def t67529 : CertTree := (.branch false t106848 [(1,t106849),(2,t106850),(4,t106851),(6,t106852)])
theorem t67529_ok : checkTreeNode 11 72 9 [3,0,0,1,0,8,0,5,2,4] [] [] t67529 = true := by
  dsimp only [t67529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106848_ok,t106849_ok,t106850_ok,t106851_ok,t106852_ok]
  decide +kernel
def t67528 : CertTree := (.dual 8 [(2,p 0x2668c628631048a1082),(1,p 0x44631848a1082),(1,p 0x631848a1082)] [])
theorem t67528_ok : checkTreeNode 11 72 9 [3,0,0,1,8,0,0,5,2,4] [] [] t67528 = true := by
  decide +kernel
def t67527 : CertTree := (.dual 2 [(1,p 0x3cd2c52901084),(1,p 0x3c63181084)] [])
theorem t67527_ok : checkTreeNode 11 72 9 [3,0,8,1,0,0,0,5,2,4] [] [] t67527 = true := by
  decide +kernel
def t67526 : CertTree := (.conflictDup 0 2 7 10)
theorem t67526_ok : checkTreeNode 11 72 9 [3,8,0,1,0,0,0,5,2,4] [] [] t67526 = true := by
  decide +kernel
def t67525 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t67525_ok : checkTreeNode 11 72 9 [3,0,0,1,0,0,0,5,2,4] [8] [] t67525 = true := by
  decide +kernel
def t67524 : CertTree := (.dual 10004 [(78,p 0x4c929069a2882),(310,p 0x3c62905922082),(930,p 0x3462905922082),(232,p 0x34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t67524_ok : checkTreeNode 11 72 9 [3,0,0,1,0,7,5,8,2,4] [] [] t67524 = true := by
  decide +kernel
def t67523 : CertTree := (.advance 3 5 t106847)
theorem t67523_ok : checkTreeNode 11 72 9 [3,0,0,1,8,7,5,0,2,4] [] [] t67523 = true := by
  dsimp only [t67523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106847_ok]
  decide +kernel
def t67522 : CertTree := (.advance 2 4 t106846)
theorem t67522_ok : checkTreeNode 11 72 9 [3,0,8,1,0,7,5,0,2,4] [] [] t67522 = true := by
  dsimp only [t67522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106846_ok]
  decide +kernel
def t67521 : CertTree := (.branch false t106842 [(2,t106843),(4,t106844),(7,t106845)])
theorem t67521_ok : checkTreeNode 11 72 9 [3,8,0,1,0,7,5,0,2,4] [] [] t67521 = true := by
  dsimp only [t67521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106842_ok,t106843_ok,t106844_ok,t106845_ok]
  decide +kernel
def t67520 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t67520_ok : checkTreeNode 11 72 9 [3,0,0,1,0,7,5,0,2,4] [8] [] t67520 = true := by
  decide +kernel
def t67519 : CertTree := (.branch false t106837 [(1,t106838),(2,t106839),(5,t106840),(7,t106841)])
theorem t67519_ok : checkTreeNode 11 72 9 [3,0,0,1,7,0,5,0,2,4] [] [] t67519 = true := by
  dsimp only [t67519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106837_ok,t106838_ok,t106839_ok,t106840_ok,t106841_ok]
  decide +kernel
def t67518 : CertTree := (.branch false t106832 [(1,t106833),(4,t106834),(5,t106835),(7,t106836)])
theorem t67518_ok : checkTreeNode 11 72 9 [3,0,7,1,0,0,5,0,2,4] [] [] t67518 = true := by
  dsimp only [t67518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106832_ok,t106833_ok,t106834_ok,t106835_ok,t106836_ok]
  decide +kernel
def t67517 : CertTree := (.conflictDup 0 2 7 9)
theorem t67517_ok : checkTreeNode 11 72 9 [3,7,0,1,0,0,5,8,2,4] [] [] t67517 = true := by
  decide +kernel
def t67516 : CertTree := (.branch false t106828 [(2,t106829),(4,t106830),(7,t106831)])
theorem t67516_ok : checkTreeNode 11 72 9 [3,7,0,1,0,8,5,0,2,4] [] [] t67516 = true := by
  dsimp only [t67516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106828_ok,t106829_ok,t106830_ok,t106831_ok]
  decide +kernel
def t67515 : CertTree := (.advance 3 5 t106827)
theorem t67515_ok : checkTreeNode 11 72 9 [3,7,0,1,8,0,5,0,2,4] [] [] t67515 = true := by
  dsimp only [t67515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106827_ok]
  decide +kernel
def t67514 : CertTree := (.advance 2 4 t106826)
theorem t67514_ok : checkTreeNode 11 72 9 [3,7,8,1,0,0,5,0,2,4] [] [] t67514 = true := by
  dsimp only [t67514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106826_ok]
  decide +kernel
def t67513 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t67513_ok : checkTreeNode 11 72 9 [3,7,0,1,0,0,5,0,2,4] [8] [] t67513 = true := by
  decide +kernel
def t36102 : CertTree := (.branch false t67525 [(1,t67526),(2,t67527),(4,t67528),(5,t67529),(6,t67530)])
theorem t36102_ok : checkTreeNode 11 72 8 [3,0,0,1,0,0,0,5,2,4] [] [] t36102 = true := by
  dsimp only [t36102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67525_ok,t67526_ok,t67527_ok,t67528_ok,t67529_ok,t67530_ok]
  decide +kernel
def t36101 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t36101_ok : checkTreeNode 11 72 8 [3,0,0,1,0,0,5,7,2,4] [] [] t36101 = true := by
  decide +kernel
def t36100 : CertTree := (.branch false t67520 [(1,t67521),(2,t67522),(4,t67523),(7,t67524)])
theorem t36100_ok : checkTreeNode 11 72 8 [3,0,0,1,0,7,5,0,2,4] [] [] t36100 = true := by
  dsimp only [t36100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67520_ok,t67521_ok,t67522_ok,t67523_ok,t67524_ok]
  decide +kernel
def t36099 : CertTree := (.advance 3 5 t67519)
theorem t36099_ok : checkTreeNode 11 72 8 [3,0,0,1,7,0,5,0,2,4] [] [] t36099 = true := by
  dsimp only [t36099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67519_ok]
  decide +kernel
def t36098 : CertTree := (.advance 2 4 t67518)
theorem t36098_ok : checkTreeNode 11 72 8 [3,0,7,1,0,0,5,0,2,4] [] [] t36098 = true := by
  dsimp only [t36098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67518_ok]
  decide +kernel
def t36097 : CertTree := (.branch false t67513 [(2,t67514),(4,t67515),(5,t67516),(7,t67517)])
theorem t36097_ok : checkTreeNode 11 72 8 [3,7,0,1,0,0,5,0,2,4] [] [] t36097 = true := by
  dsimp only [t36097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67513_ok,t67514_ok,t67515_ok,t67516_ok,t67517_ok]
  decide +kernel
def t36096 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t36096_ok : checkTreeNode 11 72 8 [3,0,0,1,0,0,5,0,2,4] [7] [] t36096 = true := by
  decide +kernel
def t16630 : CertTree := (.advance 7 9 t36102)
theorem t16630_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,0,5,2,4] [] [] t16630 = true := by
  dsimp only [t16630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36102_ok]
  decide +kernel
def t16629 : CertTree := (.branch false t36096 [(1,t36097),(2,t36098),(4,t36099),(5,t36100),(7,t36101)])
theorem t16629_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,5,0,2,4] [] [] t16629 = true := by
  dsimp only [t16629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36096_ok,t36097_ok,t36098_ok,t36099_ok,t36100_ok,t36101_ok]
  decide +kernel
def t5908 : CertTree := (.dual 8 [(1,p 0x55544f3452902946),(1,p 0xaa289e314a),(2,p 0x9a279a294a)] [])
theorem t5908_ok : checkTreeNode 11 72 6 [3,4,5,1,0,0,0,0,0,2] [] [] t5908 = true := by
  decide +kernel
def t5907 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394834518828c2),(2,p 0x2aaaa89e31482c418820c2),(2,p 0x2aa9e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t5907_ok : checkTreeNode 11 72 6 [3,4,0,1,0,0,0,0,0,2] [5] [] t5907 = true := by
  decide +kernel
def t5853 : CertTree := (.advance 8 10 t16630)
theorem t5853_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,0,5,2,4] [] [] t5853 = true := by
  dsimp only [t5853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16630_ok]
  decide +kernel
def t5852 : CertTree := (.advance 8 10 t16629)
theorem t5852_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,5,0,2,4] [] [] t5852 = true := by
  dsimp only [t5852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16629_ok]
  decide +kernel
end Pure11L72
