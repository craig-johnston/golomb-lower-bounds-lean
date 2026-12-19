import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28683 : Forces 13 101 9 [1,4,0,0,0,7,0,0,2,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step113929 : Forces 13 101 11 [1,4,8,0,0,7,0,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step113930 : Forces 13 101 11 [1,4,8,10,0,7,0,0,2,0,6,3] [] Required := by
  refine priced 10003 [(476,p 0x1931492a992730f18a40c51852882942),(953,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step181797 : Forces 13 101 12 [1,4,8,0,10,7,0,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181798 : Forces 13 101 12 [1,4,8,11,10,7,0,0,2,0,6,3] [] Required := by
  refine priced 8 [(1,p 0xc98a4974c939839ca)] ?_
  decide +kernel

theorem step408779 : Forces 13 101 15 [1,4,8,0,10,7,11,0,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434147 : Forces 13 101 16 [1,4,8,14,10,7,11,0,2,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434148 : Forces 13 101 16 [1,4,8,14,10,7,11,15,2,0,6,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step434149 : Forces 13 101 16 [1,4,8,14,10,7,11,0,2,15,6,3] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step408780 : Forces 13 101 15 [1,4,8,14,10,7,11,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step434147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434148⟩, True.intro⟩, step434149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434150 : Forces 13 101 16 [1,4,8,0,10,7,11,14,2,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434151 : Forces 13 101 16 [1,4,8,15,10,7,11,14,2,0,6,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step434152 : Forces 13 101 16 [1,4,8,0,10,7,11,14,2,15,6,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step408781 : Forces 13 101 15 [1,4,8,0,10,7,11,14,2,0,6,3] [] Required := by
  refine splitGap ?_ step434150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408782 : Forces 13 101 15 [1,4,8,0,10,7,11,0,2,14,6,3] [] Required := by
  refine priced 10002 [(1429,p 0x4c841c58841842082102),(2857,p 0x94202108)] ?_
  decide +kernel

theorem step358627 : Forces 13 101 14 [1,4,8,0,10,7,11,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step408779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408781⟩, True.intro⟩, step408782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269595 : Forces 13 101 13 [1,4,8,0,10,7,11,0,2,0,6,3] [] Required := by
  refine advance 0 3 ?_ step358627
  decide +kernel

theorem step181799 : Forces 13 101 12 [1,4,8,0,10,7,11,0,2,0,6,3] [] Required := by
  refine advance 1 3 ?_ step269595
  decide +kernel

theorem step181800 : Forces 13 101 12 [1,4,8,0,10,7,0,11,2,0,6,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step181801 : Forces 13 101 12 [1,4,8,0,10,7,0,0,2,11,6,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step113931 : Forces 13 101 11 [1,4,8,0,10,7,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181798⟩, True.intro⟩, True.intro⟩, step181799⟩, step181800⟩, True.intro⟩, step181801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181802 : Forces 13 101 12 [1,4,8,0,0,7,10,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step408783 : Forces 13 101 15 [1,4,8,11,0,7,10,0,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step434153 : Forces 13 101 16 [1,4,8,11,14,7,10,0,2,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434154 : Forces 13 101 16 [1,4,8,11,14,7,10,15,2,0,6,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step434155 : Forces 13 101 16 [1,4,8,11,14,7,10,0,2,15,6,3] [] Required := by
  refine collision 0 4 9 12 24 ?_
  decide +kernel

theorem step408784 : Forces 13 101 15 [1,4,8,11,14,7,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step434153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434154⟩, True.intro⟩, step434155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408785 : Forces 13 101 15 [1,4,8,11,0,7,10,14,2,0,6,3] [] Required := by
  refine collision 0 4 6 8 24 ?_
  decide +kernel

theorem step408786 : Forces 13 101 15 [1,4,8,11,0,7,10,0,2,14,6,3] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step358628 : Forces 13 101 14 [1,4,8,11,0,7,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step408783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408784⟩, True.intro⟩, True.intro⟩, step408785⟩, True.intro⟩, step408786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269596 : Forces 13 101 13 [1,4,8,11,0,7,10,0,2,0,6,3] [] Required := by
  refine advance 0 3 ?_ step358628
  decide +kernel

theorem step181803 : Forces 13 101 12 [1,4,8,11,0,7,10,0,2,0,6,3] [] Required := by
  refine advance 1 3 ?_ step269596
  decide +kernel

theorem step408787 : Forces 13 101 15 [1,4,8,0,11,7,10,0,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434156 : Forces 13 101 16 [1,4,8,14,11,7,10,0,2,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434157 : Forces 13 101 16 [1,4,8,14,11,7,10,15,2,0,6,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step434158 : Forces 13 101 16 [1,4,8,14,11,7,10,0,2,15,6,3] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step408788 : Forces 13 101 15 [1,4,8,14,11,7,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step434156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434157⟩, True.intro⟩, step434158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434159 : Forces 13 101 16 [1,4,8,0,11,7,10,14,2,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434160 : Forces 13 101 16 [1,4,8,15,11,7,10,14,2,0,6,3] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step434161 : Forces 13 101 16 [1,4,8,0,11,7,10,14,2,15,6,3] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step408789 : Forces 13 101 15 [1,4,8,0,11,7,10,14,2,0,6,3] [] Required := by
  refine splitGap ?_ step434159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408790 : Forces 13 101 15 [1,4,8,0,11,7,10,0,2,14,6,3] [] Required := by
  refine priced 10002 [(1429,p 0x4c841c58841842082102),(2857,p 0x94202108)] ?_
  decide +kernel

theorem step358629 : Forces 13 101 14 [1,4,8,0,11,7,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step408787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408789⟩, True.intro⟩, step408790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269597 : Forces 13 101 13 [1,4,8,0,11,7,10,0,2,0,6,3] [] Required := by
  refine advance 0 3 ?_ step358629
  decide +kernel

theorem step181804 : Forces 13 101 12 [1,4,8,0,11,7,10,0,2,0,6,3] [] Required := by
  refine advance 1 3 ?_ step269597
  decide +kernel

theorem step181805 : Forces 13 101 12 [1,4,8,0,0,7,10,11,2,0,6,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step181806 : Forces 13 101 12 [1,4,8,0,0,7,10,0,2,11,6,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step113932 : Forces 13 101 11 [1,4,8,0,0,7,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181803⟩, step181804⟩, True.intro⟩, True.intro⟩, step181805⟩, True.intro⟩, step181806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113933 : Forces 13 101 11 [1,4,8,0,0,7,0,10,2,0,6,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step113934 : Forces 13 101 11 [1,4,8,0,0,7,0,0,2,10,6,3] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step61225 : Forces 13 101 10 [1,4,8,0,0,7,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113930⟩, step113931⟩, True.intro⟩, step113932⟩, step113933⟩, True.intro⟩, step113934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28684 : Forces 13 101 9 [1,4,8,0,0,7,0,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61225
  decide +kernel

theorem step113935 : Forces 13 101 11 [1,4,0,8,0,7,0,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113936 : Forces 13 101 11 [1,4,10,8,0,7,0,0,2,0,6,3] [] Required := by
  refine priced 10003 [(714,p 0x1931492a992730f18a40a51852882942),(715,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step181807 : Forces 13 101 12 [1,4,0,8,10,7,0,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181808 : Forces 13 101 12 [1,4,11,8,10,7,0,0,2,0,6,3] [] Required := by
  refine priced 8 [(1,p 0xc98a4974c939839ca)] ?_
  decide +kernel

theorem step181809 : Forces 13 101 12 [1,4,0,8,10,7,11,0,2,0,6,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step269598 : Forces 13 101 13 [1,4,0,8,10,7,0,11,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step269599 : Forces 13 101 13 [1,4,12,8,10,7,0,11,2,0,6,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step269600 : Forces 13 101 13 [1,4,0,8,10,7,12,11,2,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step269601 : Forces 13 101 13 [1,4,0,8,10,7,0,11,2,12,6,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step181810 : Forces 13 101 12 [1,4,0,8,10,7,0,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step269598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269600⟩, True.intro⟩, True.intro⟩, step269601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181811 : Forces 13 101 12 [1,4,0,8,10,7,0,0,2,11,6,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step113937 : Forces 13 101 11 [1,4,0,8,10,7,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181809⟩, step181810⟩, True.intro⟩, step181811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181812 : Forces 13 101 12 [1,4,0,8,0,7,10,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step269602 : Forces 13 101 13 [1,4,11,8,0,7,10,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step269603 : Forces 13 101 13 [1,4,11,8,12,7,10,0,2,0,6,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step269604 : Forces 13 101 13 [1,4,11,8,0,7,10,12,2,0,6,3] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step269605 : Forces 13 101 13 [1,4,11,8,0,7,10,0,2,12,6,3] [] Required := by
  refine collision 1 4 8 12 23 ?_
  decide +kernel

theorem step181813 : Forces 13 101 12 [1,4,11,8,0,7,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269603⟩, True.intro⟩, True.intro⟩, step269604⟩, True.intro⟩, step269605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269606 : Forces 13 101 13 [1,4,0,8,11,7,10,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269607 : Forces 13 101 13 [1,4,12,8,11,7,10,0,2,0,6,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step358630 : Forces 13 101 14 [1,4,0,8,11,7,10,12,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step358631 : Forces 13 101 14 [1,4,13,8,11,7,10,12,2,0,6,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step358632 : Forces 13 101 14 [1,4,0,8,11,7,10,12,2,13,6,3] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step269608 : Forces 13 101 13 [1,4,0,8,11,7,10,12,2,0,6,3] [] Required := by
  refine splitGap ?_ step358630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269609 : Forces 13 101 13 [1,4,0,8,11,7,10,0,2,12,6,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step181814 : Forces 13 101 12 [1,4,0,8,11,7,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269608⟩, True.intro⟩, step269609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269610 : Forces 13 101 13 [1,4,0,8,0,7,10,11,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step269611 : Forces 13 101 13 [1,4,12,8,0,7,10,11,2,0,6,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step408791 : Forces 13 101 15 [1,4,0,8,12,7,10,11,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408792 : Forces 13 101 15 [1,4,14,8,12,7,10,11,2,0,6,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step408793 : Forces 13 101 15 [1,4,0,8,12,7,10,11,2,14,6,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step358633 : Forces 13 101 14 [1,4,0,8,12,7,10,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step408791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269612 : Forces 13 101 13 [1,4,0,8,12,7,10,11,2,0,6,3] [] Required := by
  refine advance 7 9 ?_ step358633
  decide +kernel

theorem step269613 : Forces 13 101 13 [1,4,0,8,0,7,10,11,2,12,6,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step181815 : Forces 13 101 12 [1,4,0,8,0,7,10,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step269610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269611⟩, True.intro⟩, step269612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181816 : Forces 13 101 12 [1,4,0,8,0,7,10,0,2,11,6,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step113938 : Forces 13 101 11 [1,4,0,8,0,7,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181813⟩, True.intro⟩, step181814⟩, True.intro⟩, True.intro⟩, step181815⟩, True.intro⟩, step181816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181817 : Forces 13 101 12 [1,4,0,8,0,7,0,10,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step358634 : Forces 13 101 14 [1,4,11,8,0,7,0,10,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step358635 : Forces 13 101 14 [1,4,11,8,13,7,0,10,2,0,6,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step358636 : Forces 13 101 14 [1,4,11,8,0,7,13,10,2,0,6,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step358637 : Forces 13 101 14 [1,4,11,8,0,7,0,10,2,13,6,3] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step269614 : Forces 13 101 13 [1,4,11,8,0,7,0,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step358634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358635⟩, True.intro⟩, step358636⟩, True.intro⟩, True.intro⟩, step358637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181818 : Forces 13 101 12 [1,4,11,8,0,7,0,10,2,0,6,3] [] Required := by
  refine advance 7 9 ?_ step269614
  decide +kernel

theorem step358638 : Forces 13 101 14 [1,4,0,8,11,7,0,10,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358639 : Forces 13 101 14 [1,4,13,8,11,7,0,10,2,0,6,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step358640 : Forces 13 101 14 [1,4,0,8,11,7,13,10,2,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step358641 : Forces 13 101 14 [1,4,0,8,11,7,0,10,2,13,6,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step269615 : Forces 13 101 13 [1,4,0,8,11,7,0,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step358638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358640⟩, True.intro⟩, True.intro⟩, step358641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181819 : Forces 13 101 12 [1,4,0,8,11,7,0,10,2,0,6,3] [] Required := by
  refine advance 7 9 ?_ step269615
  decide +kernel

theorem step358642 : Forces 13 101 14 [1,4,0,8,0,7,11,10,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step358643 : Forces 13 101 14 [1,4,13,8,0,7,11,10,2,0,6,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step358644 : Forces 13 101 14 [1,4,0,8,13,7,11,10,2,0,6,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step358645 : Forces 13 101 14 [1,4,0,8,0,7,11,10,2,13,6,3] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step269616 : Forces 13 101 13 [1,4,0,8,0,7,11,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step358642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358643⟩, True.intro⟩, step358644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181820 : Forces 13 101 12 [1,4,0,8,0,7,11,10,2,0,6,3] [] Required := by
  refine advance 7 9 ?_ step269616
  decide +kernel

theorem step181821 : Forces 13 101 12 [1,4,0,8,0,7,0,10,2,11,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113939 : Forces 13 101 11 [1,4,0,8,0,7,0,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step181817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181818⟩, True.intro⟩, step181819⟩, True.intro⟩, step181820⟩, True.intro⟩, True.intro⟩, step181821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113940 : Forces 13 101 11 [1,4,0,8,0,7,0,0,2,10,6,3] [] Required := by
  refine priced 10000 [(238,p 0x65524e61e394824418820c2),(952,p 0x5531ce61e314824418820c2),(715,p 0x5511ce61a314824318818c2),(952,p 0x739c294a)] ?_
  decide +kernel

theorem step61226 : Forces 13 101 10 [1,4,0,8,0,7,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113936⟩, True.intro⟩, step113937⟩, True.intro⟩, step113938⟩, step113939⟩, True.intro⟩, step113940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28685 : Forces 13 101 9 [1,4,0,8,0,7,0,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61226
  decide +kernel

theorem step113941 : Forces 13 101 11 [1,4,0,0,8,7,0,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step113942 : Forces 13 101 11 [1,4,10,0,8,7,0,0,2,0,6,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step181822 : Forces 13 101 12 [1,4,0,10,8,7,0,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181823 : Forces 13 101 12 [1,4,11,10,8,7,0,0,2,0,6,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step181824 : Forces 13 101 12 [1,4,0,10,8,7,11,0,2,0,6,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step269617 : Forces 13 101 13 [1,4,0,10,8,7,0,11,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step269618 : Forces 13 101 13 [1,4,12,10,8,7,0,11,2,0,6,3] [] Required := by
  refine priced 9999 [(1111,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step269619 : Forces 13 101 13 [1,4,0,10,8,7,12,11,2,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step269620 : Forces 13 101 13 [1,4,0,10,8,7,0,11,2,12,6,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step181825 : Forces 13 101 12 [1,4,0,10,8,7,0,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step269617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269619⟩, True.intro⟩, True.intro⟩, step269620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181826 : Forces 13 101 12 [1,4,0,10,8,7,0,0,2,11,6,3] [] Required := by
  refine priced 3 [(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step113943 : Forces 13 101 11 [1,4,0,10,8,7,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181824⟩, step181825⟩, True.intro⟩, step181826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181827 : Forces 13 101 12 [1,4,0,0,8,7,10,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181828 : Forces 13 101 12 [1,4,11,0,8,7,10,0,2,0,6,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step269621 : Forces 13 101 13 [1,4,0,11,8,7,10,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269622 : Forces 13 101 13 [1,4,12,11,8,7,10,0,2,0,6,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step269623 : Forces 13 101 13 [1,4,0,11,8,7,10,12,2,0,6,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step269624 : Forces 13 101 13 [1,4,0,11,8,7,10,0,2,12,6,3] [] Required := by
  refine priced 3 [(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step181829 : Forces 13 101 12 [1,4,0,11,8,7,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269623⟩, True.intro⟩, step269624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269625 : Forces 13 101 13 [1,4,0,0,8,7,10,11,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step269626 : Forces 13 101 13 [1,4,12,0,8,7,10,11,2,0,6,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step269627 : Forces 13 101 13 [1,4,0,12,8,7,10,11,2,0,6,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step269628 : Forces 13 101 13 [1,4,0,0,8,7,10,11,2,12,6,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step181830 : Forces 13 101 12 [1,4,0,0,8,7,10,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step269625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269626⟩, step269627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181831 : Forces 13 101 12 [1,4,0,0,8,7,10,0,2,11,6,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step113944 : Forces 13 101 11 [1,4,0,0,8,7,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181828⟩, step181829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181830⟩, True.intro⟩, step181831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181832 : Forces 13 101 12 [1,4,0,0,8,7,0,10,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step181833 : Forces 13 101 12 [1,4,11,0,8,7,0,10,2,0,6,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step358646 : Forces 13 101 14 [1,4,0,11,8,7,0,10,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358647 : Forces 13 101 14 [1,4,13,11,8,7,0,10,2,0,6,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step358648 : Forces 13 101 14 [1,4,0,11,8,7,13,10,2,0,6,3] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step358649 : Forces 13 101 14 [1,4,0,11,8,7,0,10,2,13,6,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step269629 : Forces 13 101 13 [1,4,0,11,8,7,0,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step358646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358648⟩, True.intro⟩, True.intro⟩, step358649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181834 : Forces 13 101 12 [1,4,0,11,8,7,0,10,2,0,6,3] [] Required := by
  refine advance 7 9 ?_ step269629
  decide +kernel

theorem step358650 : Forces 13 101 14 [1,4,0,0,8,7,11,10,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step358651 : Forces 13 101 14 [1,4,13,0,8,7,11,10,2,0,6,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step358652 : Forces 13 101 14 [1,4,0,13,8,7,11,10,2,0,6,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step358653 : Forces 13 101 14 [1,4,0,0,8,7,11,10,2,13,6,3] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step269630 : Forces 13 101 13 [1,4,0,0,8,7,11,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step358650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358651⟩, step358652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181835 : Forces 13 101 12 [1,4,0,0,8,7,11,10,2,0,6,3] [] Required := by
  refine advance 7 9 ?_ step269630
  decide +kernel

theorem step181836 : Forces 13 101 12 [1,4,0,0,8,7,0,10,2,11,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step113945 : Forces 13 101 11 [1,4,0,0,8,7,0,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step181832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181833⟩, step181834⟩, True.intro⟩, True.intro⟩, step181835⟩, True.intro⟩, True.intro⟩, step181836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113946 : Forces 13 101 11 [1,4,0,0,8,7,0,0,2,10,6,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step61227 : Forces 13 101 10 [1,4,0,0,8,7,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113942⟩, step113943⟩, True.intro⟩, True.intro⟩, step113944⟩, step113945⟩, True.intro⟩, step113946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28686 : Forces 13 101 9 [1,4,0,0,8,7,0,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61227
  decide +kernel

theorem step113947 : Forces 13 101 11 [1,4,0,0,0,7,8,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step113948 : Forces 13 101 11 [1,4,10,0,0,7,8,0,2,0,6,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step181837 : Forces 13 101 12 [1,4,0,10,0,7,8,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step181838 : Forces 13 101 12 [1,4,11,10,0,7,8,0,2,0,6,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step269631 : Forces 13 101 13 [1,4,0,10,11,7,8,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269632 : Forces 13 101 13 [1,4,12,10,11,7,8,0,2,0,6,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step269633 : Forces 13 101 13 [1,4,0,10,11,7,8,12,2,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step269634 : Forces 13 101 13 [1,4,0,10,11,7,8,0,2,12,6,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step181839 : Forces 13 101 12 [1,4,0,10,11,7,8,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269633⟩, True.intro⟩, step269634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269635 : Forces 13 101 13 [1,4,0,10,0,7,8,11,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step269636 : Forces 13 101 13 [1,4,12,10,0,7,8,11,2,0,6,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step269637 : Forces 13 101 13 [1,4,0,10,12,7,8,11,2,0,6,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step269638 : Forces 13 101 13 [1,4,0,10,0,7,8,11,2,12,6,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step181840 : Forces 13 101 12 [1,4,0,10,0,7,8,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step269635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269636⟩, True.intro⟩, step269637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181841 : Forces 13 101 12 [1,4,0,10,0,7,8,0,2,11,6,3] [] Required := by
  refine priced 25 [(1,p 0x32520e25061e39482c418820c2),(3,p 0x1525071e314824418820c2)] ?_
  decide +kernel

theorem step113949 : Forces 13 101 11 [1,4,0,10,0,7,8,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181838⟩, True.intro⟩, step181839⟩, True.intro⟩, True.intro⟩, step181840⟩, True.intro⟩, step181841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181842 : Forces 13 101 12 [1,4,0,0,10,7,8,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181843 : Forces 13 101 12 [1,4,11,0,10,7,8,0,2,0,6,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step269639 : Forces 13 101 13 [1,4,0,11,10,7,8,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269640 : Forces 13 101 13 [1,4,12,11,10,7,8,0,2,0,6,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step269641 : Forces 13 101 13 [1,4,0,11,10,7,8,12,2,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step269642 : Forces 13 101 13 [1,4,0,11,10,7,8,0,2,12,6,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step181844 : Forces 13 101 12 [1,4,0,11,10,7,8,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269641⟩, True.intro⟩, step269642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269643 : Forces 13 101 13 [1,4,0,0,10,7,8,11,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step269644 : Forces 13 101 13 [1,4,12,0,10,7,8,11,2,0,6,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step269645 : Forces 13 101 13 [1,4,0,12,10,7,8,11,2,0,6,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step269646 : Forces 13 101 13 [1,4,0,0,10,7,8,11,2,12,6,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step181845 : Forces 13 101 12 [1,4,0,0,10,7,8,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step269643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269644⟩, step269645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181846 : Forces 13 101 12 [1,4,0,0,10,7,8,0,2,11,6,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step113950 : Forces 13 101 11 [1,4,0,0,10,7,8,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181843⟩, step181844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181845⟩, True.intro⟩, step181846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181847 : Forces 13 101 12 [1,4,0,0,0,7,8,10,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step181848 : Forces 13 101 12 [1,4,11,0,0,7,8,10,2,0,6,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step181849 : Forces 13 101 12 [1,4,0,11,0,7,8,10,2,0,6,3] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] ?_
  decide +kernel

theorem step181850 : Forces 13 101 12 [1,4,0,0,11,7,8,10,2,0,6,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step181851 : Forces 13 101 12 [1,4,0,0,0,7,8,10,2,11,6,3] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step113951 : Forces 13 101 11 [1,4,0,0,0,7,8,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step181847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181848⟩, step181849⟩, step181850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113952 : Forces 13 101 11 [1,4,0,0,0,7,8,0,2,10,6,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step61228 : Forces 13 101 10 [1,4,0,0,0,7,8,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113948⟩, step113949⟩, step113950⟩, True.intro⟩, True.intro⟩, step113951⟩, True.intro⟩, step113952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28687 : Forces 13 101 9 [1,4,0,0,0,7,8,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61228
  decide +kernel

theorem step181852 : Forces 13 101 12 [1,4,0,0,0,7,0,8,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step269647 : Forces 13 101 13 [1,4,11,0,0,7,0,8,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step269648 : Forces 13 101 13 [1,4,11,12,0,7,0,8,2,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc3c62902946),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step358654 : Forces 13 101 14 [1,4,11,0,12,7,0,8,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step408794 : Forces 13 101 15 [1,4,11,13,12,7,0,8,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408795 : Forces 13 101 15 [1,4,11,13,12,7,14,8,2,0,6,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step408796 : Forces 13 101 15 [1,4,11,13,12,7,0,8,2,14,6,3] [] Required := by
  refine collision 3 5 8 12 25 ?_
  decide +kernel

theorem step358655 : Forces 13 101 14 [1,4,11,13,12,7,0,8,2,0,6,3] [] Required := by
  refine splitGap ?_ step408794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408795⟩, True.intro⟩, True.intro⟩, step408796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408797 : Forces 13 101 15 [1,4,11,0,12,7,13,8,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step408798 : Forces 13 101 15 [1,4,11,14,12,7,13,8,2,0,6,3] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step408799 : Forces 13 101 15 [1,4,11,0,12,7,13,8,2,14,6,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step358656 : Forces 13 101 14 [1,4,11,0,12,7,13,8,2,0,6,3] [] Required := by
  refine splitGap ?_ step408797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358657 : Forces 13 101 14 [1,4,11,0,12,7,0,8,2,13,6,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step269649 : Forces 13 101 13 [1,4,11,0,12,7,0,8,2,0,6,3] [] Required := by
  refine splitGap ?_ step358654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358655⟩, True.intro⟩, True.intro⟩, step358656⟩, True.intro⟩, True.intro⟩, step358657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269650 : Forces 13 101 13 [1,4,11,0,0,7,12,8,2,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x3262922d481e68841842082102),(2,p 0x162108)] ?_
  decide +kernel

theorem step269651 : Forces 13 101 13 [1,4,11,0,0,7,0,8,2,12,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step181853 : Forces 13 101 12 [1,4,11,0,0,7,0,8,2,0,6,3] [] Required := by
  refine splitGap ?_ step269647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269648⟩, step269649⟩, True.intro⟩, step269650⟩, True.intro⟩, True.intro⟩, step269651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269652 : Forces 13 101 13 [1,4,0,11,0,7,0,8,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step269653 : Forces 13 101 13 [1,4,12,11,0,7,0,8,2,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc3c62902946),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step358658 : Forces 13 101 14 [1,4,0,11,12,7,0,8,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step408800 : Forces 13 101 15 [1,4,13,11,12,7,0,8,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408801 : Forces 13 101 15 [1,4,13,11,12,7,14,8,2,0,6,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step408802 : Forces 13 101 15 [1,4,13,11,12,7,0,8,2,14,6,3] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step358659 : Forces 13 101 14 [1,4,13,11,12,7,0,8,2,0,6,3] [] Required := by
  refine splitGap ?_ step408800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408801⟩, True.intro⟩, True.intro⟩, step408802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358660 : Forces 13 101 14 [1,4,0,11,12,7,13,8,2,0,6,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step358661 : Forces 13 101 14 [1,4,0,11,12,7,0,8,2,13,6,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step269654 : Forces 13 101 13 [1,4,0,11,12,7,0,8,2,0,6,3] [] Required := by
  refine splitGap ?_ step358658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358660⟩, True.intro⟩, True.intro⟩, step358661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269655 : Forces 13 101 13 [1,4,0,11,0,7,12,8,2,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x3262922d481e314824418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step269656 : Forces 13 101 13 [1,4,0,11,0,7,0,8,2,12,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step181854 : Forces 13 101 12 [1,4,0,11,0,7,0,8,2,0,6,3] [] Required := by
  refine splitGap ?_ step269652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269653⟩, True.intro⟩, step269654⟩, True.intro⟩, step269655⟩, True.intro⟩, True.intro⟩, step269656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269657 : Forces 13 101 13 [1,4,0,0,11,7,0,8,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step358662 : Forces 13 101 14 [1,4,12,0,11,7,0,8,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step408803 : Forces 13 101 15 [1,4,12,13,11,7,0,8,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408804 : Forces 13 101 15 [1,4,12,13,11,7,14,8,2,0,6,3] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step408805 : Forces 13 101 15 [1,4,12,13,11,7,0,8,2,14,6,3] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step358663 : Forces 13 101 14 [1,4,12,13,11,7,0,8,2,0,6,3] [] Required := by
  refine splitGap ?_ step408803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408804⟩, True.intro⟩, True.intro⟩, step408805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408806 : Forces 13 101 15 [1,4,12,0,11,7,13,8,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step408807 : Forces 13 101 15 [1,4,12,14,11,7,13,8,2,0,6,3] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step408808 : Forces 13 101 15 [1,4,12,0,11,7,13,8,2,14,6,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step358664 : Forces 13 101 14 [1,4,12,0,11,7,13,8,2,0,6,3] [] Required := by
  refine splitGap ?_ step408806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358665 : Forces 13 101 14 [1,4,12,0,11,7,0,8,2,13,6,3] [] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step269658 : Forces 13 101 13 [1,4,12,0,11,7,0,8,2,0,6,3] [] Required := by
  refine splitGap ?_ step358662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358663⟩, True.intro⟩, True.intro⟩, step358664⟩, True.intro⟩, True.intro⟩, step358665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358666 : Forces 13 101 14 [1,4,0,12,11,7,0,8,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358667 : Forces 13 101 14 [1,4,13,12,11,7,0,8,2,0,6,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step358668 : Forces 13 101 14 [1,4,0,12,11,7,13,8,2,0,6,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step358669 : Forces 13 101 14 [1,4,0,12,11,7,0,8,2,13,6,3] [] Required := by
  refine collision 3 5 7 10 23 ?_
  decide +kernel

theorem step269659 : Forces 13 101 13 [1,4,0,12,11,7,0,8,2,0,6,3] [] Required := by
  refine splitGap ?_ step358666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358668⟩, True.intro⟩, True.intro⟩, step358669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358670 : Forces 13 101 14 [1,4,0,0,11,7,12,8,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step358671 : Forces 13 101 14 [1,4,13,0,11,7,12,8,2,0,6,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step358672 : Forces 13 101 14 [1,4,0,13,11,7,12,8,2,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step358673 : Forces 13 101 14 [1,4,0,0,11,7,12,8,2,13,6,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step269660 : Forces 13 101 13 [1,4,0,0,11,7,12,8,2,0,6,3] [] Required := by
  refine splitGap ?_ step358670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358671⟩, step358672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269661 : Forces 13 101 13 [1,4,0,0,11,7,0,8,2,12,6,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step181855 : Forces 13 101 12 [1,4,0,0,11,7,0,8,2,0,6,3] [] Required := by
  refine splitGap ?_ step269657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269658⟩, step269659⟩, True.intro⟩, True.intro⟩, step269660⟩, True.intro⟩, True.intro⟩, step269661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181856 : Forces 13 101 12 [1,4,0,0,0,7,11,8,2,0,6,3] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c520528e4cd2c418820c2),(588,p 0x64c52452903cd24418820c2),(2353,p 0x59218c6)] ?_
  decide +kernel

theorem step181857 : Forces 13 101 12 [1,4,0,0,0,7,0,8,2,11,6,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step113953 : Forces 13 101 11 [1,4,0,0,0,7,0,8,2,0,6,3] [] Required := by
  refine splitGap ?_ step181852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181853⟩, step181854⟩, step181855⟩, True.intro⟩, step181856⟩, True.intro⟩, True.intro⟩, step181857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61229 : Forces 13 101 10 [1,4,0,0,0,7,0,8,2,0,6,3] [] Required := by
  refine advance 7 9 ?_ step113953
  decide +kernel

theorem step28688 : Forces 13 101 9 [1,4,0,0,0,7,0,8,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61229
  decide +kernel

theorem step28689 : Forces 13 101 9 [1,4,0,0,0,7,0,0,2,8,6,3] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step13109 : Forces 13 101 8 [1,4,0,0,0,7,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step28683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28684⟩, step28685⟩, step28686⟩, True.intro⟩, step28687⟩, step28688⟩, True.intro⟩, step28689⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
