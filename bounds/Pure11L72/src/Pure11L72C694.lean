import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221810 : CertTree := (.conflictDup 1 3 7 10)
theorem t221810_ok : checkTreeNode 11 72 15 [1,3,14,5,7,13,10,9,2,6] [] [] t221810 = true := by
  decide +kernel
def t221809 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t221809_ok : checkTreeNode 11 72 15 [1,3,0,5,7,13,10,9,2,6] [14] [] t221809 = true := by
  decide +kernel
def t221808 : CertTree := (.conflictDup 1 3 7 10)
theorem t221808_ok : checkTreeNode 11 72 15 [1,3,14,5,7,13,10,6,2,9] [] [] t221808 = true := by
  decide +kernel
def t221807 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221807_ok : checkTreeNode 11 72 15 [1,3,0,5,7,13,10,6,2,9] [14] [] t221807 = true := by
  decide +kernel
def t210901 : CertTree := (.conflictDup 0 3 6 8)
theorem t210901_ok : checkTreeNode 11 72 14 [1,3,13,5,11,12,10,7,2,6] [] [] t210901 = true := by
  decide +kernel
def t210900 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t210900_ok : checkTreeNode 11 72 14 [1,3,0,5,11,12,10,7,2,6] [13] [] t210900 = true := by
  decide +kernel
def t210899 : CertTree := (.conflictDup 2 4 6 8)
theorem t210899_ok : checkTreeNode 11 72 14 [1,3,13,5,12,10,11,7,2,6] [] [] t210899 = true := by
  decide +kernel
def t210898 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t210898_ok : checkTreeNode 11 72 14 [1,3,0,5,12,10,11,7,2,6] [13] [] t210898 = true := by
  decide +kernel
def t210897 : CertTree := (.conflictDup 0 3 7 10)
theorem t210897_ok : checkTreeNode 11 72 14 [1,3,13,5,10,12,7,9,2,6] [] [] t210897 = true := by
  decide +kernel
def t210896 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t210896_ok : checkTreeNode 11 72 14 [1,3,0,5,10,12,7,9,2,6] [13] [] t210896 = true := by
  decide +kernel
def t210895 : CertTree := (.branch false t221809 [(2,t221810)])
theorem t210895_ok : checkTreeNode 11 72 14 [1,3,0,5,7,13,10,9,2,6] [] [] t210895 = true := by
  dsimp only [t210895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221809_ok,t221810_ok]
  decide +kernel
def t210894 : CertTree := (.conflictDup 0 3 7 10)
theorem t210894_ok : checkTreeNode 11 72 14 [1,3,13,5,7,0,10,9,2,6] [] [] t210894 = true := by
  decide +kernel
def t210893 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t210893_ok : checkTreeNode 11 72 14 [1,3,0,5,7,0,10,9,2,6] [13] [] t210893 = true := by
  decide +kernel
def t210892 : CertTree := (.conflictDup 2 4 6 9)
theorem t210892_ok : checkTreeNode 11 72 14 [1,3,13,5,12,11,10,6,2,7] [] [] t210892 = true := by
  decide +kernel
def t210891 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t210891_ok : checkTreeNode 11 72 14 [1,3,0,5,12,11,10,6,2,7] [13] [] t210891 = true := by
  decide +kernel
def t210890 : CertTree := (.conflictDup 2 4 6 8)
theorem t210890_ok : checkTreeNode 11 72 14 [1,3,13,5,11,10,12,6,2,7] [] [] t210890 = true := by
  decide +kernel
def t210889 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t210889_ok : checkTreeNode 11 72 14 [1,3,0,5,11,10,12,6,2,7] [13] [] t210889 = true := by
  decide +kernel
def t210888 : CertTree := (.branch false t221807 [(2,t221808)])
theorem t210888_ok : checkTreeNode 11 72 14 [1,3,0,5,7,13,10,6,2,9] [] [] t210888 = true := by
  dsimp only [t210888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221807_ok,t221808_ok]
  decide +kernel
def t210887 : CertTree := (.conflictDup 0 3 7 10)
theorem t210887_ok : checkTreeNode 11 72 14 [1,3,13,5,7,0,10,6,2,9] [] [] t210887 = true := by
  decide +kernel
def t210886 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210886_ok : checkTreeNode 11 72 14 [1,3,0,5,7,0,10,6,2,9] [13] [] t210886 = true := by
  decide +kernel
def t189691 : CertTree := (.conflictDup 3 5 6 8)
theorem t189691_ok : checkTreeNode 11 72 13 [1,3,0,5,12,11,10,7,2,6] [] [] t189691 = true := by
  decide +kernel
def t189690 : CertTree := (.conflictDup 1 3 7 10)
theorem t189690_ok : checkTreeNode 11 72 13 [1,3,12,5,0,11,10,7,2,6] [] [] t189690 = true := by
  decide +kernel
def t189689 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189689_ok : checkTreeNode 11 72 13 [1,3,0,5,0,11,10,7,2,6] [12] [] t189689 = true := by
  decide +kernel
def t189688 : CertTree := (.branch false t210900 [(2,t210901)])
theorem t189688_ok : checkTreeNode 11 72 13 [1,3,0,5,11,12,10,7,2,6] [] [] t189688 = true := by
  dsimp only [t189688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210900_ok,t210901_ok]
  decide +kernel
def t189687 : CertTree := (.conflictDup 1 3 7 10)
theorem t189687_ok : checkTreeNode 11 72 13 [1,3,12,5,11,0,10,7,2,6] [] [] t189687 = true := by
  decide +kernel
def t189686 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189686_ok : checkTreeNode 11 72 13 [1,3,0,5,11,0,10,7,2,6] [12] [] t189686 = true := by
  decide +kernel
def t189685 : CertTree := (.branch false t210898 [(2,t210899)])
theorem t189685_ok : checkTreeNode 11 72 13 [1,3,0,5,12,10,11,7,2,6] [] [] t189685 = true := by
  dsimp only [t189685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210898_ok,t210899_ok]
  decide +kernel
def t189684 : CertTree := (.conflictDup 1 3 7 10)
theorem t189684_ok : checkTreeNode 11 72 13 [1,3,12,5,0,10,11,7,2,6] [] [] t189684 = true := by
  decide +kernel
def t189683 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189683_ok : checkTreeNode 11 72 13 [1,3,0,5,0,10,11,7,2,6] [12] [] t189683 = true := by
  decide +kernel
def t189682 : CertTree := (.conflictDup 4 6 6 9)
theorem t189682_ok : checkTreeNode 11 72 13 [1,3,0,5,11,10,12,7,2,6] [] [] t189682 = true := by
  decide +kernel
def t189681 : CertTree := (.conflictDup 1 3 7 10)
theorem t189681_ok : checkTreeNode 11 72 13 [1,3,12,5,11,10,0,7,2,6] [] [] t189681 = true := by
  decide +kernel
def t189680 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t189680_ok : checkTreeNode 11 72 13 [1,3,0,5,11,10,0,7,2,6] [12] [] t189680 = true := by
  decide +kernel
def t189679 : CertTree := (.branch false t210896 [(2,t210897)])
theorem t189679_ok : checkTreeNode 11 72 13 [1,3,0,5,10,12,7,9,2,6] [] [] t189679 = true := by
  dsimp only [t189679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210896_ok,t210897_ok]
  decide +kernel
def t189678 : CertTree := (.conflictDup 2 4 7 10)
theorem t189678_ok : checkTreeNode 11 72 13 [1,3,12,5,10,0,7,9,2,6] [] [] t189678 = true := by
  decide +kernel
def t189677 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189677_ok : checkTreeNode 11 72 13 [1,3,0,5,10,0,7,9,2,6] [12] [] t189677 = true := by
  decide +kernel
def t189676 : CertTree := (.branch false t210893 [(2,t210894),(5,t210895)])
theorem t189676_ok : checkTreeNode 11 72 13 [1,3,0,5,7,0,10,9,2,6] [] [] t189676 = true := by
  dsimp only [t189676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210893_ok,t210894_ok,t210895_ok]
  decide +kernel
def t189675 : CertTree := (.branch false t210891 [(2,t210892)])
theorem t189675_ok : checkTreeNode 11 72 13 [1,3,0,5,12,11,10,6,2,7] [] [] t189675 = true := by
  dsimp only [t189675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210891_ok,t210892_ok]
  decide +kernel
def t189674 : CertTree := (.conflictDup 1 3 7 10)
theorem t189674_ok : checkTreeNode 11 72 13 [1,3,12,5,0,11,10,6,2,7] [] [] t189674 = true := by
  decide +kernel
def t189673 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189673_ok : checkTreeNode 11 72 13 [1,3,0,5,0,11,10,6,2,7] [12] [] t189673 = true := by
  decide +kernel
def t189672 : CertTree := (.conflictDup 3 5 6 8)
theorem t189672_ok : checkTreeNode 11 72 13 [1,3,0,5,12,10,11,6,2,7] [] [] t189672 = true := by
  decide +kernel
def t189671 : CertTree := (.conflictDup 1 3 7 10)
theorem t189671_ok : checkTreeNode 11 72 13 [1,3,12,5,0,10,11,6,2,7] [] [] t189671 = true := by
  decide +kernel
def t189670 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t189670_ok : checkTreeNode 11 72 13 [1,3,0,5,0,10,11,6,2,7] [12] [] t189670 = true := by
  decide +kernel
def t189669 : CertTree := (.branch false t210889 [(2,t210890)])
theorem t189669_ok : checkTreeNode 11 72 13 [1,3,0,5,11,10,12,6,2,7] [] [] t189669 = true := by
  dsimp only [t189669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210889_ok,t210890_ok]
  decide +kernel
def t189668 : CertTree := (.conflictDup 1 3 7 10)
theorem t189668_ok : checkTreeNode 11 72 13 [1,3,12,5,11,10,0,6,2,7] [] [] t189668 = true := by
  decide +kernel
def t189667 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t189667_ok : checkTreeNode 11 72 13 [1,3,0,5,11,10,0,6,2,7] [12] [] t189667 = true := by
  decide +kernel
def t189666 : CertTree := (.branch false t210886 [(2,t210887),(5,t210888)])
theorem t189666_ok : checkTreeNode 11 72 13 [1,3,0,5,7,0,10,6,2,9] [] [] t189666 = true := by
  dsimp only [t189666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210886_ok,t210887_ok,t210888_ok]
  decide +kernel
def t159685 : CertTree := (.branch false t189689 [(2,t189690),(4,t189691)])
theorem t159685_ok : checkTreeNode 11 72 12 [1,3,0,5,0,11,10,7,2,6] [] [] t159685 = true := by
  dsimp only [t159685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189689_ok,t189690_ok,t189691_ok]
  decide +kernel
def t159684 : CertTree := (.branch false t189686 [(2,t189687),(5,t189688)])
theorem t159684_ok : checkTreeNode 11 72 12 [1,3,0,5,11,0,10,7,2,6] [] [] t159684 = true := by
  dsimp only [t159684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189686_ok,t189687_ok,t189688_ok]
  decide +kernel
def t159683 : CertTree := (.conflictDup 0 3 7 10)
theorem t159683_ok : checkTreeNode 11 72 12 [1,3,11,5,0,0,10,7,2,6] [] [] t159683 = true := by
  decide +kernel
def t159682 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t159682_ok : checkTreeNode 11 72 12 [1,3,0,5,0,0,10,7,2,6] [11] [] t159682 = true := by
  decide +kernel
def t159681 : CertTree := (.branch false t189683 [(2,t189684),(4,t189685)])
theorem t159681_ok : checkTreeNode 11 72 12 [1,3,0,5,0,10,11,7,2,6] [] [] t159681 = true := by
  dsimp only [t159681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189683_ok,t189684_ok,t189685_ok]
  decide +kernel
def t159680 : CertTree := (.branch false t189680 [(2,t189681),(6,t189682)])
theorem t159680_ok : checkTreeNode 11 72 12 [1,3,0,5,11,10,0,7,2,6] [] [] t159680 = true := by
  dsimp only [t159680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189680_ok,t189681_ok,t189682_ok]
  decide +kernel
def t159679 : CertTree := (.conflictDup 0 3 7 10)
theorem t159679_ok : checkTreeNode 11 72 12 [1,3,11,5,0,10,0,7,2,6] [] [] t159679 = true := by
  decide +kernel
def t159678 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t159678_ok : checkTreeNode 11 72 12 [1,3,0,5,0,10,0,7,2,6] [11] [] t159678 = true := by
  decide +kernel
def t159677 : CertTree := (.branch false t189677 [(2,t189678),(5,t189679)])
theorem t159677_ok : checkTreeNode 11 72 12 [1,3,0,5,10,0,7,9,2,6] [] [] t159677 = true := by
  dsimp only [t159677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189677_ok,t189678_ok,t189679_ok]
  decide +kernel
def t159676 : CertTree := (.conflictDup 3 6 6 10)
theorem t159676_ok : checkTreeNode 11 72 12 [1,3,0,5,11,9,7,10,2,6] [] [] t159676 = true := by
  decide +kernel
def t159675 : CertTree := (.conflictDup 1 4 6 9)
theorem t159675_ok : checkTreeNode 11 72 12 [1,3,11,5,0,9,7,10,2,6] [] [] t159675 = true := by
  decide +kernel
def t159674 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159674_ok : checkTreeNode 11 72 12 [1,3,0,5,0,9,7,10,2,6] [11] [] t159674 = true := by
  decide +kernel
def t159673 : CertTree := (.conflictDup 4 6 7 10)
theorem t159673_ok : checkTreeNode 11 72 12 [1,3,0,5,10,9,7,11,2,6] [] [] t159673 = true := by
  decide +kernel
def t159672 : CertTree := (.conflictDup 2 4 5 7)
theorem t159672_ok : checkTreeNode 11 72 12 [1,3,11,5,10,9,7,0,2,6] [] [] t159672 = true := by
  decide +kernel
def t159671 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t159671_ok : checkTreeNode 11 72 12 [1,3,0,5,10,9,7,0,2,6] [11] [] t159671 = true := by
  decide +kernel
def t159670 : CertTree := (.conflictDup 0 4 7 10)
theorem t159670_ok : checkTreeNode 11 72 12 [1,3,10,5,0,9,7,11,2,6] [] [] t159670 = true := by
  decide +kernel
def t159669 : CertTree := (.conflictDup 3 5 5 7)
theorem t159669_ok : checkTreeNode 11 72 12 [1,3,10,5,11,9,7,0,2,6] [] [] t159669 = true := by
  decide +kernel
def t159668 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t159668_ok : checkTreeNode 11 72 12 [1,3,10,5,0,9,7,0,2,6] [11] [] t159668 = true := by
  decide +kernel
def t159667 : CertTree := (.conflictDup 5 7 7 10)
theorem t159667_ok : checkTreeNode 11 72 12 [1,3,0,5,9,11,7,10,2,6] [] [] t159667 = true := by
  decide +kernel
def t159666 : CertTree := (.conflictDup 2 5 6 10)
theorem t159666_ok : checkTreeNode 11 72 12 [1,3,11,5,9,0,7,10,2,6] [] [] t159666 = true := by
  decide +kernel
def t159665 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159665_ok : checkTreeNode 11 72 12 [1,3,0,5,9,0,7,10,2,6] [11] [] t159665 = true := by
  decide +kernel
def t159664 : CertTree := (.conflictDup 4 6 7 10)
theorem t159664_ok : checkTreeNode 11 72 12 [1,3,0,5,9,10,7,11,2,6] [] [] t159664 = true := by
  decide +kernel
def t159663 : CertTree := (.conflictDup 1 4 4 6)
theorem t159663_ok : checkTreeNode 11 72 12 [1,3,11,5,9,10,7,0,2,6] [] [] t159663 = true := by
  decide +kernel
def t159662 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t159662_ok : checkTreeNode 11 72 12 [1,3,0,5,9,10,7,0,2,6] [11] [] t159662 = true := by
  decide +kernel
def t159661 : CertTree := (.conflictDup 4 6 7 10)
theorem t159661_ok : checkTreeNode 11 72 12 [1,3,0,5,11,7,9,10,2,6] [] [] t159661 = true := by
  decide +kernel
def t159660 : CertTree := (.conflictDup 1 4 6 8)
theorem t159660_ok : checkTreeNode 11 72 12 [1,3,11,5,0,7,9,10,2,6] [] [] t159660 = true := by
  decide +kernel
def t159659 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159659_ok : checkTreeNode 11 72 12 [1,3,0,5,0,7,9,10,2,6] [11] [] t159659 = true := by
  decide +kernel
def t159658 : CertTree := (.conflictDup 3 6 6 9)
theorem t159658_ok : checkTreeNode 11 72 12 [1,3,0,5,10,7,9,11,2,6] [] [] t159658 = true := by
  decide +kernel
def t159657 : CertTree := (.conflictDup 2 4 5 7)
theorem t159657_ok : checkTreeNode 11 72 12 [1,3,11,5,10,7,9,0,2,6] [] [] t159657 = true := by
  decide +kernel
def t159656 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t159656_ok : checkTreeNode 11 72 12 [1,3,0,5,10,7,9,0,2,6] [11] [] t159656 = true := by
  decide +kernel
def t159655 : CertTree := (.conflictDup 0 4 7 10)
theorem t159655_ok : checkTreeNode 11 72 12 [1,3,10,5,0,7,9,11,2,6] [] [] t159655 = true := by
  decide +kernel
def t159654 : CertTree := (.conflictDup 3 5 5 7)
theorem t159654_ok : checkTreeNode 11 72 12 [1,3,10,5,11,7,9,0,2,6] [] [] t159654 = true := by
  decide +kernel
def t159653 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t159653_ok : checkTreeNode 11 72 12 [1,3,10,5,0,7,9,0,2,6] [11] [] t159653 = true := by
  decide +kernel
def t159652 : CertTree := (.conflictDup 5 7 7 10)
theorem t159652_ok : checkTreeNode 11 72 12 [1,3,0,5,9,7,11,10,2,6] [] [] t159652 = true := by
  decide +kernel
def t159651 : CertTree := (.conflictDup 2 4 4 6)
theorem t159651_ok : checkTreeNode 11 72 12 [1,3,11,5,9,7,0,10,2,6] [] [] t159651 = true := by
  decide +kernel
def t159650 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t159650_ok : checkTreeNode 11 72 12 [1,3,0,5,9,7,0,10,2,6] [11] [] t159650 = true := by
  decide +kernel
def t159649 : CertTree := (.conflictDup 3 6 6 8)
theorem t159649_ok : checkTreeNode 11 72 12 [1,3,0,5,9,7,10,11,2,6] [] [] t159649 = true := by
  decide +kernel
def t159648 : CertTree := (.conflictDup 2 4 4 6)
theorem t159648_ok : checkTreeNode 11 72 12 [1,3,11,5,9,7,10,0,2,6] [] [] t159648 = true := by
  decide +kernel
def t159647 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t159647_ok : checkTreeNode 11 72 12 [1,3,0,5,9,7,10,0,2,6] [11] [] t159647 = true := by
  decide +kernel
def t159646 : CertTree := (.advance 3 5 t189676)
theorem t159646_ok : checkTreeNode 11 72 12 [1,3,0,5,7,0,10,9,2,6] [] [] t159646 = true := by
  dsimp only [t159646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189676_ok]
  decide +kernel
def t159645 : CertTree := (.conflictDup 5 7 7 10)
theorem t159645_ok : checkTreeNode 11 72 12 [1,3,0,5,7,10,9,11,2,6] [] [] t159645 = true := by
  decide +kernel
def t159644 : CertTree := (.conflictDup 1 4 5 7)
theorem t159644_ok : checkTreeNode 11 72 12 [1,3,11,5,7,10,9,0,2,6] [] [] t159644 = true := by
  decide +kernel
def t159643 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t159643_ok : checkTreeNode 11 72 12 [1,3,0,5,7,10,9,0,2,6] [11] [] t159643 = true := by
  decide +kernel
def t159642 : CertTree := (.conflictDup 5 7 7 10)
theorem t159642_ok : checkTreeNode 11 72 12 [1,3,0,5,7,9,10,11,2,6] [] [] t159642 = true := by
  decide +kernel
def t159641 : CertTree := (.conflictDup 1 4 5 7)
theorem t159641_ok : checkTreeNode 11 72 12 [1,3,11,5,7,9,10,0,2,6] [] [] t159641 = true := by
  decide +kernel
def t159640 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t159640_ok : checkTreeNode 11 72 12 [1,3,0,5,7,9,10,0,2,6] [11] [] t159640 = true := by
  decide +kernel
def t159639 : CertTree := (.branch false t189673 [(2,t189674),(4,t189675)])
theorem t159639_ok : checkTreeNode 11 72 12 [1,3,0,5,0,11,10,6,2,7] [] [] t159639 = true := by
  dsimp only [t159639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189673_ok,t189674_ok,t189675_ok]
  decide +kernel
def t159638 : CertTree := (.conflictDup 3 5 6 8)
theorem t159638_ok : checkTreeNode 11 72 12 [1,3,0,5,11,0,10,6,2,7] [] [] t159638 = true := by
  decide +kernel
def t159637 : CertTree := (.conflictDup 0 3 7 10)
theorem t159637_ok : checkTreeNode 11 72 12 [1,3,11,5,0,0,10,6,2,7] [] [] t159637 = true := by
  decide +kernel
def t159636 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t159636_ok : checkTreeNode 11 72 12 [1,3,0,5,0,0,10,6,2,7] [11] [] t159636 = true := by
  decide +kernel
def t159635 : CertTree := (.branch false t189670 [(2,t189671),(4,t189672)])
theorem t159635_ok : checkTreeNode 11 72 12 [1,3,0,5,0,10,11,6,2,7] [] [] t159635 = true := by
  dsimp only [t159635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189670_ok,t189671_ok,t189672_ok]
  decide +kernel
def t159634 : CertTree := (.branch false t189667 [(2,t189668),(6,t189669)])
theorem t159634_ok : checkTreeNode 11 72 12 [1,3,0,5,11,10,0,6,2,7] [] [] t159634 = true := by
  dsimp only [t159634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189667_ok,t189668_ok,t189669_ok]
  decide +kernel
def t159633 : CertTree := (.conflictDup 0 3 7 10)
theorem t159633_ok : checkTreeNode 11 72 12 [1,3,11,5,0,10,0,6,2,7] [] [] t159633 = true := by
  decide +kernel
def t159632 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t159632_ok : checkTreeNode 11 72 12 [1,3,0,5,0,10,0,6,2,7] [11] [] t159632 = true := by
  decide +kernel
def t159631 : CertTree := (.conflictDup 5 7 7 10)
theorem t159631_ok : checkTreeNode 11 72 12 [1,3,0,5,9,11,7,6,2,10] [] [] t159631 = true := by
  decide +kernel
def t159630 : CertTree := (.conflictDup 2 5 6 10)
theorem t159630_ok : checkTreeNode 11 72 12 [1,3,11,5,9,0,7,6,2,10] [] [] t159630 = true := by
  decide +kernel
def t159629 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159629_ok : checkTreeNode 11 72 12 [1,3,0,5,9,0,7,6,2,10] [11] [] t159629 = true := by
  decide +kernel
def t159628 : CertTree := (.conflictDup 5 7 7 10)
theorem t159628_ok : checkTreeNode 11 72 12 [1,3,0,5,9,7,11,6,2,10] [] [] t159628 = true := by
  decide +kernel
def t159627 : CertTree := (.conflictDup 2 4 4 6)
theorem t159627_ok : checkTreeNode 11 72 12 [1,3,11,5,9,7,0,6,2,10] [] [] t159627 = true := by
  decide +kernel
def t159626 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t159626_ok : checkTreeNode 11 72 12 [1,3,0,5,9,7,0,6,2,10] [11] [] t159626 = true := by
  decide +kernel
def t159625 : CertTree := (.advance 3 5 t189666)
theorem t159625_ok : checkTreeNode 11 72 12 [1,3,0,5,7,0,10,6,2,9] [] [] t159625 = true := by
  dsimp only [t159625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189666_ok]
  decide +kernel
def t123273 : CertTree := (.branch false t159682 [(2,t159683),(4,t159684),(5,t159685)])
theorem t123273_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,10,7,2,6] [] [] t123273 = true := by
  dsimp only [t123273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159682_ok,t159683_ok,t159684_ok,t159685_ok]
  decide +kernel
def t123272 : CertTree := (.branch false t159678 [(2,t159679),(4,t159680),(6,t159681)])
theorem t123272_ok : checkTreeNode 11 72 11 [1,3,0,5,0,10,0,7,2,6] [] [] t123272 = true := by
  dsimp only [t123272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159678_ok,t159679_ok,t159680_ok,t159681_ok]
  decide +kernel
def t123271 : CertTree := (.conflictDup 3 5 7 10)
theorem t123271_ok : checkTreeNode 11 72 11 [1,3,0,5,10,0,0,7,2,6] [] [] t123271 = true := by
  decide +kernel
def t123270 : CertTree := (.conflictDup 2 4 7 10)
theorem t123270_ok : checkTreeNode 11 72 11 [1,3,10,5,0,0,0,7,2,6] [] [] t123270 = true := by
  decide +kernel
def t123269 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t123269_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,0,7,2,6] [10] [] t123269 = true := by
  decide +kernel
def t123268 : CertTree := (.conflictDup 5 7 7 10)
theorem t123268_ok : checkTreeNode 11 72 11 [1,3,0,5,0,10,7,9,2,6] [] [] t123268 = true := by
  decide +kernel
def t123267 : CertTree := (.advance 7 9 t159677)
theorem t123267_ok : checkTreeNode 11 72 11 [1,3,0,5,10,0,7,9,2,6] [] [] t123267 = true := by
  dsimp only [t123267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159677_ok]
  decide +kernel
def t123266 : CertTree := (.conflictDup 1 4 6 9)
theorem t123266_ok : checkTreeNode 11 72 11 [1,3,10,5,0,0,7,9,2,6] [] [] t123266 = true := by
  decide +kernel
def t123265 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t123265_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,7,9,2,6] [10] [] t123265 = true := by
  decide +kernel
def t123264 : CertTree := (.branch false t159674 [(2,t159675),(4,t159676)])
theorem t123264_ok : checkTreeNode 11 72 11 [1,3,0,5,0,9,7,10,2,6] [] [] t123264 = true := by
  dsimp only [t123264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159674_ok,t159675_ok,t159676_ok]
  decide +kernel
def t123263 : CertTree := (.branch false t159671 [(2,t159672),(7,t159673)])
theorem t123263_ok : checkTreeNode 11 72 11 [1,3,0,5,10,9,7,0,2,6] [] [] t123263 = true := by
  dsimp only [t123263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159671_ok,t159672_ok,t159673_ok]
  decide +kernel
def t123262 : CertTree := (.branch false t159668 [(4,t159669),(7,t159670)])
theorem t123262_ok : checkTreeNode 11 72 11 [1,3,10,5,0,9,7,0,2,6] [] [] t123262 = true := by
  dsimp only [t123262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159668_ok,t159669_ok,t159670_ok]
  decide +kernel
def t123261 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] [])
theorem t123261_ok : checkTreeNode 11 72 11 [1,3,0,5,0,9,7,0,2,6] [10] [] t123261 = true := by
  decide +kernel
def t123260 : CertTree := (.branch false t159665 [(2,t159666),(5,t159667)])
theorem t123260_ok : checkTreeNode 11 72 11 [1,3,0,5,9,0,7,10,2,6] [] [] t123260 = true := by
  dsimp only [t123260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159665_ok,t159666_ok,t159667_ok]
  decide +kernel
def t123259 : CertTree := (.branch false t159662 [(2,t159663),(7,t159664)])
theorem t123259_ok : checkTreeNode 11 72 11 [1,3,0,5,9,10,7,0,2,6] [] [] t123259 = true := by
  dsimp only [t123259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159662_ok,t159663_ok,t159664_ok]
  decide +kernel
def t123258 : CertTree := (.conflictDup 0 3 3 5)
theorem t123258_ok : checkTreeNode 11 72 11 [1,3,10,5,9,0,7,0,2,6] [] [] t123258 = true := by
  decide +kernel
def t123257 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t123257_ok : checkTreeNode 11 72 11 [1,3,0,5,9,0,7,0,2,6] [10] [] t123257 = true := by
  decide +kernel
def t123256 : CertTree := (.conflictDup 5 7 7 10)
theorem t123256_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,10,9,2,6] [] [] t123256 = true := by
  decide +kernel
def t123255 : CertTree := (.conflictDup 4 6 7 10)
theorem t123255_ok : checkTreeNode 11 72 11 [1,3,0,5,10,7,0,9,2,6] [] [] t123255 = true := by
  decide +kernel
def t123254 : CertTree := (.dual 10000 [(1667,p 0x131ce61a2948),(1666,p 0xf1ce61a2948)] [])
theorem t123254_ok : checkTreeNode 11 72 11 [1,3,10,5,0,7,0,9,2,6] [] [] t123254 = true := by
  decide +kernel
def t123253 : CertTree := (.dual 10 [(1,p 0x1520e61e31482c418820c2),(1,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123253_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,0,9,2,6] [10] [] t123253 = true := by
  decide +kernel
def t123252 : CertTree := (.branch false t159659 [(2,t159660),(4,t159661)])
theorem t123252_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,9,10,2,6] [] [] t123252 = true := by
  dsimp only [t123252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159659_ok,t159660_ok,t159661_ok]
  decide +kernel
def t123251 : CertTree := (.branch false t159656 [(2,t159657),(7,t159658)])
theorem t123251_ok : checkTreeNode 11 72 11 [1,3,0,5,10,7,9,0,2,6] [] [] t123251 = true := by
  dsimp only [t123251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159656_ok,t159657_ok,t159658_ok]
  decide +kernel
def t123250 : CertTree := (.branch false t159653 [(4,t159654),(7,t159655)])
theorem t123250_ok : checkTreeNode 11 72 11 [1,3,10,5,0,7,9,0,2,6] [] [] t123250 = true := by
  dsimp only [t123250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159653_ok,t159654_ok,t159655_ok]
  decide +kernel
def t123249 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t123249_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,9,0,2,6] [10] [] t123249 = true := by
  decide +kernel
def t123248 : CertTree := (.branch false t159650 [(2,t159651),(6,t159652)])
theorem t123248_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,0,10,2,6] [] [] t123248 = true := by
  dsimp only [t123248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159650_ok,t159651_ok,t159652_ok]
  decide +kernel
def t123247 : CertTree := (.branch false t159647 [(2,t159648),(7,t159649)])
theorem t123247_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,10,0,2,6] [] [] t123247 = true := by
  dsimp only [t123247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159647_ok,t159648_ok,t159649_ok]
  decide +kernel
def t123246 : CertTree := (.conflictDup 0 3 3 5)
theorem t123246_ok : checkTreeNode 11 72 11 [1,3,10,5,9,7,0,0,2,6] [] [] t123246 = true := by
  decide +kernel
def t123245 : CertTree := (.dual 10003 [(1429,p 0x154c739839ca2c418820c2),(1428,p 0x2639ce)] [])
theorem t123245_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,0,0,2,6] [10] [] t123245 = true := by
  decide +kernel
def t123244 : CertTree := (.advance 7 9 t159646)
theorem t123244_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,10,9,2,6] [] [] t123244 = true := by
  dsimp only [t123244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159646_ok]
  decide +kernel
def t123243 : CertTree := (.conflictDup 4 6 7 10)
theorem t123243_ok : checkTreeNode 11 72 11 [1,3,0,5,7,10,0,9,2,6] [] [] t123243 = true := by
  decide +kernel
def t123242 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t123242_ok : checkTreeNode 11 72 11 [1,3,10,5,7,0,0,9,2,6] [] [] t123242 = true := by
  decide +kernel
def t123241 : CertTree := (.dual 4 [(1,p 0x1134631420c6),(1,p 0x3c631820c6),(1,p 0x1e318c)] [])
theorem t123241_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,0,9,2,6] [10] [] t123241 = true := by
  decide +kernel
def t123240 : CertTree := (.conflictDup 3 5 7 9)
theorem t123240_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,9,10,2,6] [] [] t123240 = true := by
  decide +kernel
def t123239 : CertTree := (.branch false t159643 [(2,t159644),(7,t159645)])
theorem t123239_ok : checkTreeNode 11 72 11 [1,3,0,5,7,10,9,0,2,6] [] [] t123239 = true := by
  dsimp only [t123239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159643_ok,t159644_ok,t159645_ok]
  decide +kernel
def t123238 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t123238_ok : checkTreeNode 11 72 11 [1,3,10,5,7,0,9,0,2,6] [] [] t123238 = true := by
  decide +kernel
def t123237 : CertTree := (.dual 9998 [(833,p 0x2a520e3c731439882c518828c2),(2500,p 0x4a1034631418c6)] [])
theorem t123237_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,9,0,2,6] [10] [] t123237 = true := by
  decide +kernel
def t123236 : CertTree := (.conflictDup 3 5 7 9)
theorem t123236_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,0,10,2,6] [] [] t123236 = true := by
  decide +kernel
def t123235 : CertTree := (.branch false t159640 [(2,t159641),(7,t159642)])
theorem t123235_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,10,0,2,6] [] [] t123235 = true := by
  dsimp only [t123235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159640_ok,t159641_ok,t159642_ok]
  decide +kernel
def t123234 : CertTree := (.dual 10001 [(1429,p 0x154c739839ca),(1428,p 0x2639ce)] [])
theorem t123234_ok : checkTreeNode 11 72 11 [1,3,10,5,7,9,0,0,2,6] [] [] t123234 = true := by
  decide +kernel
def t123233 : CertTree := (.dual 10003 [(1429,p 0x154c739839ca2c418820c2),(1428,p 0x2639ce)] [])
theorem t123233_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,0,0,2,6] [10] [] t123233 = true := by
  decide +kernel
def t123232 : CertTree := (.branch false t159636 [(2,t159637),(4,t159638),(5,t159639)])
theorem t123232_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,10,6,2,7] [] [] t123232 = true := by
  dsimp only [t123232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159636_ok,t159637_ok,t159638_ok,t159639_ok]
  decide +kernel
def t123231 : CertTree := (.branch false t159632 [(2,t159633),(4,t159634),(6,t159635)])
theorem t123231_ok : checkTreeNode 11 72 11 [1,3,0,5,0,10,0,6,2,7] [] [] t123231 = true := by
  dsimp only [t123231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159632_ok,t159633_ok,t159634_ok,t159635_ok]
  decide +kernel
def t123230 : CertTree := (.conflictDup 3 5 7 10)
theorem t123230_ok : checkTreeNode 11 72 11 [1,3,0,5,10,0,0,6,2,7] [] [] t123230 = true := by
  decide +kernel
def t123229 : CertTree := (.conflictDup 2 4 7 10)
theorem t123229_ok : checkTreeNode 11 72 11 [1,3,10,5,0,0,0,6,2,7] [] [] t123229 = true := by
  decide +kernel
def t123228 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t123228_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,0,6,2,7] [10] [] t123228 = true := by
  decide +kernel
def t123227 : CertTree := (.conflictDup 5 7 7 10)
theorem t123227_ok : checkTreeNode 11 72 11 [1,3,0,5,0,10,7,6,2,9] [] [] t123227 = true := by
  decide +kernel
def t123226 : CertTree := (.conflictDup 3 5 6 9)
theorem t123226_ok : checkTreeNode 11 72 11 [1,3,0,5,10,0,7,6,2,9] [] [] t123226 = true := by
  decide +kernel
def t123225 : CertTree := (.conflictDup 2 4 6 9)
theorem t123225_ok : checkTreeNode 11 72 11 [1,3,10,5,0,0,7,6,2,9] [] [] t123225 = true := by
  decide +kernel
def t123224 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t123224_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,7,6,2,9] [10] [] t123224 = true := by
  decide +kernel
def t123223 : CertTree := (.branch false t159629 [(2,t159630),(5,t159631)])
theorem t123223_ok : checkTreeNode 11 72 11 [1,3,0,5,9,0,7,6,2,10] [] [] t123223 = true := by
  dsimp only [t123223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159629_ok,t159630_ok,t159631_ok]
  decide +kernel
def t123222 : CertTree := (.dual 10001 [(1333,p 0xa94a48a520528e2c418820c2),(334,p 0x54a524529029470e18c4),(3333,p 0x5294)] [])
theorem t123222_ok : checkTreeNode 11 72 11 [1,3,0,5,9,10,7,6,2,0] [] [] t123222 = true := by
  decide +kernel
def t123221 : CertTree := (.conflictDup 2 4 6 9)
theorem t123221_ok : checkTreeNode 11 72 11 [1,3,10,5,9,0,7,6,2,0] [] [] t123221 = true := by
  decide +kernel
def t123220 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t123220_ok : checkTreeNode 11 72 11 [1,3,0,5,9,0,7,6,2,0] [10] [] t123220 = true := by
  decide +kernel
def t123219 : CertTree := (.conflictDup 5 7 7 10)
theorem t123219_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,10,6,2,9] [] [] t123219 = true := by
  decide +kernel
def t123218 : CertTree := (.conflictDup 4 6 7 10)
theorem t123218_ok : checkTreeNode 11 72 11 [1,3,0,5,10,7,0,6,2,9] [] [] t123218 = true := by
  decide +kernel
def t123217 : CertTree := (.dual 4 [(1,p 0x1120e61a3148)] [])
theorem t123217_ok : checkTreeNode 11 72 11 [1,3,10,5,0,7,0,6,2,9] [] [] t123217 = true := by
  decide +kernel
def t123216 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123216_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,0,6,2,9] [10] [] t123216 = true := by
  decide +kernel
def t123215 : CertTree := (.branch false t159626 [(2,t159627),(6,t159628)])
theorem t123215_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,0,6,2,10] [] [] t123215 = true := by
  dsimp only [t123215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159626_ok,t159627_ok,t159628_ok]
  decide +kernel
def t123214 : CertTree := (.conflictDup 4 6 6 8)
theorem t123214_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,10,6,2,0] [] [] t123214 = true := by
  decide +kernel
def t123213 : CertTree := (.conflictDup 0 3 3 5)
theorem t123213_ok : checkTreeNode 11 72 11 [1,3,10,5,9,7,0,6,2,0] [] [] t123213 = true := by
  decide +kernel
def t123212 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123212_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,0,6,2,0] [10] [] t123212 = true := by
  decide +kernel
def t123211 : CertTree := (.advance 8 10 t159625)
theorem t123211_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,10,6,2,9] [] [] t123211 = true := by
  dsimp only [t123211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159625_ok]
  decide +kernel
def t123210 : CertTree := (.conflictDup 4 6 7 10)
theorem t123210_ok : checkTreeNode 11 72 11 [1,3,0,5,7,10,0,6,2,9] [] [] t123210 = true := by
  decide +kernel
def t123209 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t123209_ok : checkTreeNode 11 72 11 [1,3,10,5,7,0,0,6,2,9] [] [] t123209 = true := by
  decide +kernel
def t123208 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t123208_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,0,6,2,9] [10] [] t123208 = true := by
  decide +kernel
def t123207 : CertTree := (.conflictDup 3 5 8 10)
theorem t123207_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,9,6,2,10] [] [] t123207 = true := by
  decide +kernel
def t123206 : CertTree := (.conflictDup 4 6 6 9)
theorem t123206_ok : checkTreeNode 11 72 11 [1,3,0,5,7,10,9,6,2,0] [] [] t123206 = true := by
  decide +kernel
def t123205 : CertTree := (.conflictDup 2 4 6 8)
theorem t123205_ok : checkTreeNode 11 72 11 [1,3,10,5,7,0,9,6,2,0] [] [] t123205 = true := by
  decide +kernel
def t123204 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t123204_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,9,6,2,0] [10] [] t123204 = true := by
  decide +kernel
def t123203 : CertTree := (.conflictDup 3 5 8 10)
theorem t123203_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,0,6,2,10] [] [] t123203 = true := by
  decide +kernel
def t123202 : CertTree := (.conflictDup 4 6 6 8)
theorem t123202_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,10,6,2,0] [] [] t123202 = true := by
  decide +kernel
def t123201 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123201_ok : checkTreeNode 11 72 11 [1,3,10,5,7,9,0,6,2,0] [] [] t123201 = true := by
  decide +kernel
def t123200 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t123200_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,0,6,2,0] [10] [] t123200 = true := by
  decide +kernel
def t84593 : CertTree := (.branch false t123269 [(2,t123270),(4,t123271),(5,t123272),(6,t123273)])
theorem t84593_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,0,7,2,6] [] [] t84593 = true := by
  dsimp only [t84593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123269_ok,t123270_ok,t123271_ok,t123272_ok,t123273_ok]
  decide +kernel
def t84592 : CertTree := (.branch false t123265 [(2,t123266),(4,t123267),(5,t123268)])
theorem t84592_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,7,9,2,6] [] [] t84592 = true := by
  dsimp only [t84592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123265_ok,t123266_ok,t123267_ok,t123268_ok]
  decide +kernel
def t84591 : CertTree := (.branch false t123261 [(2,t123262),(4,t123263),(7,t123264)])
theorem t84591_ok : checkTreeNode 11 72 10 [1,3,0,5,0,9,7,0,2,6] [] [] t84591 = true := by
  dsimp only [t84591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123261_ok,t123262_ok,t123263_ok,t123264_ok]
  decide +kernel
def t84590 : CertTree := (.branch false t123257 [(2,t123258),(5,t123259),(7,t123260)])
theorem t84590_ok : checkTreeNode 11 72 10 [1,3,0,5,9,0,7,0,2,6] [] [] t84590 = true := by
  dsimp only [t84590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123257_ok,t123258_ok,t123259_ok,t123260_ok]
  decide +kernel
def t84589 : CertTree := (.dual 2 [(1,p 0x94207962948)] [])
theorem t84589_ok : checkTreeNode 11 72 10 [1,3,9,5,0,0,7,0,2,6] [] [] t84589 = true := by
  decide +kernel
def t84588 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t84588_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,7,0,2,6] [9] [] t84588 = true := by
  decide +kernel
def t84587 : CertTree := (.branch false t123253 [(2,t123254),(4,t123255),(6,t123256)])
theorem t84587_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,0,9,2,6] [] [] t84587 = true := by
  dsimp only [t84587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123253_ok,t123254_ok,t123255_ok,t123256_ok]
  decide +kernel
def t84586 : CertTree := (.branch false t123249 [(2,t123250),(4,t123251),(7,t123252)])
theorem t84586_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,9,0,2,6] [] [] t84586 = true := by
  dsimp only [t84586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123249_ok,t123250_ok,t123251_ok,t123252_ok]
  decide +kernel
def t84585 : CertTree := (.branch false t123245 [(2,t123246),(6,t123247),(7,t123248)])
theorem t84585_ok : checkTreeNode 11 72 10 [1,3,0,5,9,7,0,0,2,6] [] [] t84585 = true := by
  dsimp only [t84585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123245_ok,t123246_ok,t123247_ok,t123248_ok]
  decide +kernel
def t84584 : CertTree := (.dual 2 [(1,p 0x4cf1ce6162948)] [])
theorem t84584_ok : checkTreeNode 11 72 10 [1,3,9,5,0,7,0,0,2,6] [] [] t84584 = true := by
  decide +kernel
def t84583 : CertTree := (.dual 20 [(2,p 0x55520e61e31482c418820c2),(1,p 0x5511ce61a314824418820c2),(2,p 0x111ce7162948)] [])
theorem t84583_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,0,0,2,6] [9] [] t84583 = true := by
  decide +kernel
def t84582 : CertTree := (.branch false t123241 [(2,t123242),(5,t123243),(6,t123244)])
theorem t84582_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,0,9,2,6] [] [] t84582 = true := by
  dsimp only [t84582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123241_ok,t123242_ok,t123243_ok,t123244_ok]
  decide +kernel
def t84581 : CertTree := (.branch false t123237 [(2,t123238),(5,t123239),(7,t123240)])
theorem t84581_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,9,0,2,6] [] [] t84581 = true := by
  dsimp only [t84581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123237_ok,t123238_ok,t123239_ok,t123240_ok]
  decide +kernel
def t84580 : CertTree := (.branch false t123233 [(2,t123234),(6,t123235),(7,t123236)])
theorem t84580_ok : checkTreeNode 11 72 10 [1,3,0,5,7,9,0,0,2,6] [] [] t84580 = true := by
  dsimp only [t84580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123233_ok,t123234_ok,t123235_ok,t123236_ok]
  decide +kernel
def t84579 : CertTree := (.conflictDup 1 3 3 5)
theorem t84579_ok : checkTreeNode 11 72 10 [1,3,9,5,7,0,0,0,2,6] [] [] t84579 = true := by
  decide +kernel
def t84578 : CertTree := (.dual 9999 [(714,p 0x5553c731431882c518828c2),(2857,p 0x4cf34631418c6),(715,p 0x3c631818c6)] [])
theorem t84578_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,0,0,2,6] [9] [] t84578 = true := by
  decide +kernel
def t84577 : CertTree := (.branch false t123228 [(2,t123229),(4,t123230),(5,t123231),(6,t123232)])
theorem t84577_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,0,6,2,7] [] [] t84577 = true := by
  dsimp only [t84577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123228_ok,t123229_ok,t123230_ok,t123231_ok,t123232_ok]
  decide +kernel
def t84576 : CertTree := (.branch false t123224 [(2,t123225),(4,t123226),(5,t123227)])
theorem t84576_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,7,6,2,9] [] [] t84576 = true := by
  dsimp only [t84576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123224_ok,t123225_ok,t123226_ok,t123227_ok]
  decide +kernel
def t84575 : CertTree := (.dual 10003 [(1429,p 0x54a524529029471e31482c418820c2),(1428,p 0x54a524294a)] [])
theorem t84575_ok : checkTreeNode 11 72 10 [1,3,0,5,0,9,7,6,2,0] [] [] t84575 = true := by
  decide +kernel
def t84574 : CertTree := (.branch false t123220 [(2,t123221),(5,t123222),(9,t123223)])
theorem t84574_ok : checkTreeNode 11 72 10 [1,3,0,5,9,0,7,6,2,0] [] [] t84574 = true := by
  dsimp only [t84574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123220_ok,t123221_ok,t123222_ok,t123223_ok]
  decide +kernel
def t84573 : CertTree := (.conflictDup 0 3 6 8)
theorem t84573_ok : checkTreeNode 11 72 10 [1,3,9,5,0,0,7,6,2,0] [] [] t84573 = true := by
  decide +kernel
def t84572 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t84572_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,7,6,2,0] [9] [] t84572 = true := by
  decide +kernel
def t84571 : CertTree := (.branch false t123216 [(2,t123217),(4,t123218),(6,t123219)])
theorem t84571_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,0,6,2,9] [] [] t84571 = true := by
  dsimp only [t84571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123216_ok,t123217_ok,t123218_ok,t123219_ok]
  decide +kernel
def t84570 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0x54a524294a)] [])
theorem t84570_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,9,6,2,0] [] [] t84570 = true := by
  decide +kernel
def t84569 : CertTree := (.branch false t123212 [(2,t123213),(6,t123214),(9,t123215)])
theorem t84569_ok : checkTreeNode 11 72 10 [1,3,0,5,9,7,0,6,2,0] [] [] t84569 = true := by
  dsimp only [t84569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123212_ok,t123213_ok,t123214_ok,t123215_ok]
  decide +kernel
def t84568 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t84568_ok : checkTreeNode 11 72 10 [1,3,9,5,0,7,0,6,2,0] [] [] t84568 = true := by
  decide +kernel
def t84567 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t84567_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,0,6,2,0] [9] [] t84567 = true := by
  decide +kernel
def t84566 : CertTree := (.branch false t123208 [(2,t123209),(5,t123210),(6,t123211)])
theorem t84566_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,0,6,2,9] [] [] t84566 = true := by
  dsimp only [t84566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123208_ok,t123209_ok,t123210_ok,t123211_ok]
  decide +kernel
def t84565 : CertTree := (.branch false t123204 [(2,t123205),(5,t123206),(9,t123207)])
theorem t84565_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,9,6,2,0] [] [] t84565 = true := by
  dsimp only [t84565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123204_ok,t123205_ok,t123206_ok,t123207_ok]
  decide +kernel
def t84564 : CertTree := (.branch false t123200 [(2,t123201),(6,t123202),(9,t123203)])
theorem t84564_ok : checkTreeNode 11 72 10 [1,3,0,5,7,9,0,6,2,0] [] [] t84564 = true := by
  dsimp only [t84564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123200_ok,t123201_ok,t123202_ok,t123203_ok]
  decide +kernel
def t84563 : CertTree := (.conflictDup 1 3 3 5)
theorem t84563_ok : checkTreeNode 11 72 10 [1,3,9,5,7,0,0,6,2,0] [] [] t84563 = true := by
  decide +kernel
def t84562 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t84562_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,0,6,2,0] [9] [] t84562 = true := by
  decide +kernel
def t50544 : CertTree := (.conflictDup 0 3 8 10)
theorem t50544_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,7,0,2,8] [] [] t50544 = true := by
  decide +kernel
def t50543 : CertTree := (.conflictDup 0 3 7 9)
theorem t50543_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,7,8,2,0] [] [] t50543 = true := by
  decide +kernel
def t50542 : CertTree := (.dual 2 [(1,p 0xa94a4894202908)] [])
theorem t50542_ok : checkTreeNode 11 72 9 [1,3,6,0,5,8,7,0,2,0] [] [] t50542 = true := by
  decide +kernel
def t50541 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t50541_ok : checkTreeNode 11 72 9 [1,3,6,8,5,0,7,0,2,0] [] [] t50541 = true := by
  decide +kernel
def t50540 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t50540_ok : checkTreeNode 11 72 9 [1,3,6,0,5,0,7,0,2,0] [8] [] t50540 = true := by
  decide +kernel
def t50539 : CertTree := (.advance 7 9 t84593)
theorem t50539_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,0,7,2,6] [] [] t50539 = true := by
  dsimp only [t50539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84593_ok]
  decide +kernel
def t50538 : CertTree := (.branch false t84588 [(2,t84589),(4,t84590),(5,t84591),(7,t84592)])
theorem t50538_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,7,0,2,6] [] [] t50538 = true := by
  dsimp only [t50538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84588_ok,t84589_ok,t84590_ok,t84591_ok,t84592_ok]
  decide +kernel
def t50537 : CertTree := (.branch false t84583 [(2,t84584),(4,t84585),(6,t84586),(7,t84587)])
theorem t50537_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,0,0,2,6] [] [] t50537 = true := by
  dsimp only [t50537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84583_ok,t84584_ok,t84585_ok,t84586_ok,t84587_ok]
  decide +kernel
def t50536 : CertTree := (.branch false t84578 [(2,t84579),(5,t84580),(6,t84581),(7,t84582)])
theorem t50536_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,0,0,2,6] [] [] t50536 = true := by
  dsimp only [t50536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84578_ok,t84579_ok,t84580_ok,t84581_ok,t84582_ok]
  decide +kernel
def t50535 : CertTree := (.advance 8 10 t84577)
theorem t50535_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,0,6,2,7] [] [] t50535 = true := by
  dsimp only [t50535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84577_ok]
  decide +kernel
def t50534 : CertTree := (.branch false t84572 [(2,t84573),(4,t84574),(5,t84575),(9,t84576)])
theorem t50534_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,7,6,2,0] [] [] t50534 = true := by
  dsimp only [t50534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84572_ok,t84573_ok,t84574_ok,t84575_ok,t84576_ok]
  decide +kernel
def t50533 : CertTree := (.branch false t84567 [(2,t84568),(4,t84569),(6,t84570),(9,t84571)])
theorem t50533_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,0,6,2,0] [] [] t50533 = true := by
  dsimp only [t50533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84567_ok,t84568_ok,t84569_ok,t84570_ok,t84571_ok]
  decide +kernel
def t50532 : CertTree := (.branch false t84562 [(2,t84563),(5,t84564),(6,t84565),(9,t84566)])
theorem t50532_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,0,6,2,0] [] [] t50532 = true := by
  dsimp only [t50532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84562_ok,t84563_ok,t84564_ok,t84565_ok,t84566_ok]
  decide +kernel
def t25904 : CertTree := (.conflictDup 1 3 8 10)
theorem t25904_ok : checkTreeNode 11 72 8 [1,3,6,0,5,0,0,0,2,7] [] [] t25904 = true := by
  decide +kernel
def t25903 : CertTree := (.conflictDup 1 3 7 9)
theorem t25903_ok : checkTreeNode 11 72 8 [1,3,6,0,5,0,0,7,2,0] [] [] t25903 = true := by
  decide +kernel
def t25902 : CertTree := (.branch false t50540 [(3,t50541),(5,t50542),(7,t50543),(9,t50544)])
theorem t25902_ok : checkTreeNode 11 72 8 [1,3,6,0,5,0,7,0,2,0] [] [] t25902 = true := by
  dsimp only [t25902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50540_ok,t50541_ok,t50542_ok,t50543_ok,t50544_ok]
  decide +kernel
def t25901 : CertTree := (.dual 10005 [(455,p 0x1529492aa92730939478c41862083102),(2727,p 0x2a52924c739c2108),(1363,p 0xa94a48739c2108)] [])
theorem t25901_ok : checkTreeNode 11 72 8 [1,3,6,0,5,7,0,0,2,0] [] [] t25901 = true := by
  decide +kernel
def t25900 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t25900_ok : checkTreeNode 11 72 8 [1,3,6,7,5,0,0,0,2,0] [] [] t25900 = true := by
  decide +kernel
def t25899 : CertTree := (.dual 30 [(1,p 0x2a529255554831478c41852082902),(2,p 0x2a529255544731468a41842082102),(2,p 0x2a529254f3c63142908),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t25899_ok : checkTreeNode 11 72 8 [1,3,6,0,5,0,0,0,2,0] [7] [] t25899 = true := by
  decide +kernel
def t25898 : CertTree := (.advance 8 10 t50539)
theorem t25898_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,0,7,2,6] [] [] t25898 = true := by
  dsimp only [t25898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50539_ok]
  decide +kernel
def t25897 : CertTree := (.advance 8 10 t50538)
theorem t25897_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,7,0,2,6] [] [] t25897 = true := by
  dsimp only [t25897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50538_ok]
  decide +kernel
def t25896 : CertTree := (.advance 8 10 t50537)
theorem t25896_ok : checkTreeNode 11 72 8 [1,3,0,5,0,7,0,0,2,6] [] [] t25896 = true := by
  dsimp only [t25896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50537_ok]
  decide +kernel
def t25895 : CertTree := (.advance 8 10 t50536)
theorem t25895_ok : checkTreeNode 11 72 8 [1,3,0,5,7,0,0,0,2,6] [] [] t25895 = true := by
  dsimp only [t25895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50536_ok]
  decide +kernel
def t25894 : CertTree := (.dual 8 [(1,p 0x1544f3452902946),(1,p 0x2289e314a),(2,p 0x2279a294a)] [])
theorem t25894_ok : checkTreeNode 11 72 8 [1,3,7,5,0,0,0,0,2,6] [] [] t25894 = true := by
  decide +kernel
def t25893 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t25893_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,0,0,2,6] [7] [] t25893 = true := by
  decide +kernel
def t25892 : CertTree := (.advance 7 9 t50535)
theorem t25892_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,0,6,2,7] [] [] t25892 = true := by
  dsimp only [t25892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50535_ok]
  decide +kernel
def t25891 : CertTree := (.advance 7 9 t50534)
theorem t25891_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,7,6,2,0] [] [] t25891 = true := by
  dsimp only [t25891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50534_ok]
  decide +kernel
def t25890 : CertTree := (.advance 7 9 t50533)
theorem t25890_ok : checkTreeNode 11 72 8 [1,3,0,5,0,7,0,6,2,0] [] [] t25890 = true := by
  dsimp only [t25890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50533_ok]
  decide +kernel
def t25889 : CertTree := (.advance 7 9 t50532)
theorem t25889_ok : checkTreeNode 11 72 8 [1,3,0,5,7,0,0,6,2,0] [] [] t25889 = true := by
  dsimp only [t25889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50532_ok]
  decide +kernel
def t25888 : CertTree := (.dual 30 [(1,p 0x15294914a4155511ca40c51852882942),(2,p 0x54a52452905513c62902946),(2,p 0x2a529229481e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t25888_ok : checkTreeNode 11 72 8 [1,3,7,5,0,0,0,6,2,0] [] [] t25888 = true := by
  decide +kernel
def t25887 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t25887_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,0,6,2,0] [7] [] t25887 = true := by
  decide +kernel
def t10513 : CertTree := (.branch false t25899 [(3,t25900),(5,t25901),(6,t25902),(7,t25903),(9,t25904)])
theorem t10513_ok : checkTreeNode 11 72 7 [1,3,6,0,5,0,0,0,2,0] [] [] t10513 = true := by
  dsimp only [t10513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25899_ok,t25900_ok,t25901_ok,t25902_ok,t25903_ok,t25904_ok]
  decide +kernel
def t10512 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t10512_ok : checkTreeNode 11 72 7 [1,3,0,0,5,0,0,0,2,0] [6] [] t10512 = true := by
  decide +kernel
def t10511 : CertTree := (.branch false t25893 [(2,t25894),(4,t25895),(5,t25896),(6,t25897),(7,t25898)])
theorem t10511_ok : checkTreeNode 11 72 7 [1,3,0,5,0,0,0,0,2,6] [] [] t10511 = true := by
  dsimp only [t10511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25893_ok,t25894_ok,t25895_ok,t25896_ok,t25897_ok,t25898_ok]
  decide +kernel
def t10510 : CertTree := (.branch false t25887 [(2,t25888),(4,t25889),(5,t25890),(6,t25891),(9,t25892)])
theorem t10510_ok : checkTreeNode 11 72 7 [1,3,0,5,0,0,0,6,2,0] [] [] t10510 = true := by
  dsimp only [t10510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25887_ok,t25888_ok,t25889_ok,t25890_ok,t25891_ok,t25892_ok]
  decide +kernel
end Pure11L72
