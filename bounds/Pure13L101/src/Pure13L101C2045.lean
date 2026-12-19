import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97341 : Forces 13 101 10 [4,1,0,7,0,3,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97342 : Forces 13 101 10 [4,1,9,7,0,3,0,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step97343 : Forces 13 101 10 [4,1,0,7,9,3,0,0,0,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0x32cb2992730839441c834618830c2),(834,p 0xba689e39cc)] ?_
  decide +kernel

theorem step163177 : Forces 13 101 11 [4,1,0,7,0,3,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step163178 : Forces 13 101 11 [4,1,10,7,0,3,9,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step163179 : Forces 13 101 11 [4,1,0,7,10,3,9,0,0,0,6,2] [] Required := by
  refine priced 8 [(1,p 0xcb29928388418420a2c518820c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step249811 : Forces 13 101 12 [4,1,0,7,0,3,9,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249812 : Forces 13 101 12 [4,1,11,7,0,3,9,10,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step249813 : Forces 13 101 12 [4,1,0,7,11,3,9,10,0,0,6,2] [] Required := by
  refine priced 10005 [(556,p 0x65931281493894984a4a34618830c2),(1111,p 0xca64a501c318818c2),(1111,p 0x2a4a52)] ?_
  decide +kernel

theorem step402797 : Forces 13 101 14 [4,1,0,7,0,3,9,10,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step402798 : Forces 13 101 14 [4,1,13,7,0,3,9,10,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step402799 : Forces 13 101 14 [4,1,0,7,13,3,9,10,11,0,6,2] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step402800 : Forces 13 101 14 [4,1,0,7,0,3,9,10,11,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step346812 : Forces 13 101 13 [4,1,0,7,0,3,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step402797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402798⟩, True.intro⟩, step402799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249814 : Forces 13 101 12 [4,1,0,7,0,3,9,10,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step346812
  decide +kernel

theorem step249815 : Forces 13 101 12 [4,1,0,7,0,3,9,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step163180 : Forces 13 101 11 [4,1,0,7,0,3,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step249811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249812⟩, True.intro⟩, step249813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249814⟩, step249815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163181 : Forces 13 101 11 [4,1,0,7,0,3,9,0,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step249816 : Forces 13 101 12 [4,1,0,7,0,3,9,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step249817 : Forces 13 101 12 [4,1,11,7,0,3,9,0,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step249818 : Forces 13 101 12 [4,1,0,7,11,3,9,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step402801 : Forces 13 101 14 [4,1,0,7,0,3,9,11,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step402802 : Forces 13 101 14 [4,1,13,7,0,3,9,11,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step402803 : Forces 13 101 14 [4,1,0,7,13,3,9,11,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step402804 : Forces 13 101 14 [4,1,0,7,0,3,9,11,13,10,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step346813 : Forces 13 101 13 [4,1,0,7,0,3,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step402801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402802⟩, True.intro⟩, step402803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249819 : Forces 13 101 12 [4,1,0,7,0,3,9,11,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step346813
  decide +kernel

theorem step249820 : Forces 13 101 12 [4,1,0,7,0,3,9,0,11,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step163182 : Forces 13 101 11 [4,1,0,7,0,3,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step249816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249817⟩, True.intro⟩, step249818⟩, True.intro⟩, True.intro⟩, step249819⟩, step249820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97344 : Forces 13 101 10 [4,1,0,7,0,3,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step163177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163178⟩, True.intro⟩, step163179⟩, True.intro⟩, True.intro⟩, step163180⟩, step163181⟩, step163182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163183 : Forces 13 101 11 [4,1,0,7,0,3,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163184 : Forces 13 101 11 [4,1,10,7,0,3,0,9,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step163185 : Forces 13 101 11 [4,1,0,7,10,3,0,9,0,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0992730839441c834618830c2),(1667,p 0x5494a439ce)] ?_
  decide +kernel

theorem step249821 : Forces 13 101 12 [4,1,0,7,0,3,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249822 : Forces 13 101 12 [4,1,11,7,0,3,10,9,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step249823 : Forces 13 101 12 [4,1,0,7,11,3,10,9,0,0,6,2] [] Required := by
  refine priced 10005 [(556,p 0x65931281493894984a4a34618830c2),(1111,p 0xca64a501c318818c2),(1111,p 0x2a4a52)] ?_
  decide +kernel

theorem step346814 : Forces 13 101 13 [4,1,0,7,0,3,10,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346815 : Forces 13 101 13 [4,1,12,7,0,3,10,9,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step346816 : Forces 13 101 13 [4,1,0,7,12,3,10,9,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step346817 : Forces 13 101 13 [4,1,0,7,0,3,10,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step249824 : Forces 13 101 12 [4,1,0,7,0,3,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step346814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346815⟩, True.intro⟩, step346816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249825 : Forces 13 101 12 [4,1,0,7,0,3,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step163186 : Forces 13 101 11 [4,1,0,7,0,3,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step249821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249822⟩, True.intro⟩, step249823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249824⟩, step249825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249826 : Forces 13 101 12 [4,1,0,7,0,3,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249827 : Forces 13 101 12 [4,1,11,7,0,3,0,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step249828 : Forces 13 101 12 [4,1,0,7,11,3,0,9,10,0,6,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520a94730939441c834618830c2),(1,p 0xc98a48c520a92730839439c834618828c2)] ?_
  decide +kernel

theorem step346818 : Forces 13 101 13 [4,1,0,7,0,3,11,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346819 : Forces 13 101 13 [4,1,12,7,0,3,11,9,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step346820 : Forces 13 101 13 [4,1,0,7,12,3,11,9,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step346821 : Forces 13 101 13 [4,1,0,7,0,3,11,9,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step249829 : Forces 13 101 12 [4,1,0,7,0,3,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step346818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346819⟩, True.intro⟩, step346820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249830 : Forces 13 101 12 [4,1,0,7,0,3,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step163187 : Forces 13 101 11 [4,1,0,7,0,3,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step249826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249827⟩, True.intro⟩, step249828⟩, True.intro⟩, step249829⟩, True.intro⟩, True.intro⟩, step249830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249831 : Forces 13 101 12 [4,1,0,7,0,3,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249832 : Forces 13 101 12 [4,1,11,7,0,3,0,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step249833 : Forces 13 101 12 [4,1,0,7,11,3,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step346822 : Forces 13 101 13 [4,1,0,7,0,3,11,9,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346823 : Forces 13 101 13 [4,1,12,7,0,3,11,9,0,10,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step402805 : Forces 13 101 14 [4,1,0,7,12,3,11,9,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402806 : Forces 13 101 14 [4,1,13,7,12,3,11,9,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step402807 : Forces 13 101 14 [4,1,0,7,12,3,11,9,13,10,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step346824 : Forces 13 101 13 [4,1,0,7,12,3,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step402805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402808 : Forces 13 101 14 [4,1,0,7,0,3,11,9,12,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step402809 : Forces 13 101 14 [4,1,13,7,0,3,11,9,12,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step402810 : Forces 13 101 14 [4,1,0,7,13,3,11,9,12,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step346825 : Forces 13 101 13 [4,1,0,7,0,3,11,9,12,10,6,2] [] Required := by
  refine splitGap ?_ step402808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402809⟩, True.intro⟩, step402810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249834 : Forces 13 101 12 [4,1,0,7,0,3,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step346822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346823⟩, True.intro⟩, step346824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346826 : Forces 13 101 13 [4,1,0,7,0,3,0,9,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step346827 : Forces 13 101 13 [4,1,12,7,0,3,0,9,11,10,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step402811 : Forces 13 101 14 [4,1,0,7,12,3,0,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step402812 : Forces 13 101 14 [4,1,13,7,12,3,0,9,11,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step402813 : Forces 13 101 14 [4,1,0,7,12,3,13,9,11,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step346828 : Forces 13 101 13 [4,1,0,7,12,3,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step402811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346829 : Forces 13 101 13 [4,1,0,7,0,3,12,9,11,10,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step249835 : Forces 13 101 12 [4,1,0,7,0,3,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step346826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346827⟩, True.intro⟩, step346828⟩, True.intro⟩, step346829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163188 : Forces 13 101 11 [4,1,0,7,0,3,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step249831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249832⟩, True.intro⟩, step249833⟩, True.intro⟩, step249834⟩, True.intro⟩, step249835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97345 : Forces 13 101 10 [4,1,0,7,0,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step163183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163184⟩, True.intro⟩, step163185⟩, True.intro⟩, step163186⟩, True.intro⟩, step163187⟩, step163188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163189 : Forces 13 101 11 [4,1,0,7,0,3,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163190 : Forces 13 101 11 [4,1,10,7,0,3,0,0,9,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x1931493299273111ca40c51862883142),(4,p 0x3262924d320e61e3148),(3,p 0x4210)] ?_
  decide +kernel

theorem step249836 : Forces 13 101 12 [4,1,0,7,10,3,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step249837 : Forces 13 101 12 [4,1,11,7,10,3,0,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step249838 : Forces 13 101 12 [4,1,0,7,10,3,11,0,9,0,6,2] [] Required := by
  refine priced 9997 [(333,p 0xc98a4992907148309414420834618830c2),(1000,p 0x3262924c941c420c24418820c2),(334,p 0xa5284210)] ?_
  decide +kernel

theorem step249839 : Forces 13 101 12 [4,1,0,7,10,3,0,11,9,0,6,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step249840 : Forces 13 101 12 [4,1,0,7,10,3,0,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step163191 : Forces 13 101 11 [4,1,0,7,10,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step249836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249838⟩, step249839⟩, True.intro⟩, step249840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249841 : Forces 13 101 12 [4,1,0,7,0,3,10,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step249842 : Forces 13 101 12 [4,1,11,7,0,3,10,0,9,0,6,2] [] Required := by
  refine priced 10002 [(147,p 0xc98a493250712830f1ca40a51852882942),(1324,p 0x193149264a0e21061e3148),(147,p 0x192d49264a0e21061e3148),(441,p 0x14a51325071a2948)] ?_
  decide +kernel

theorem step249843 : Forces 13 101 12 [4,1,0,7,11,3,10,0,9,0,6,2] [] Required := by
  refine priced 9997 [(333,p 0xc98a4992907148309414420834618830c2),(1000,p 0x3262924c941c420c24418820c2),(334,p 0xa5284210)] ?_
  decide +kernel

theorem step346830 : Forces 13 101 13 [4,1,0,7,0,3,10,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346831 : Forces 13 101 13 [4,1,12,7,0,3,10,11,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step346832 : Forces 13 101 13 [4,1,0,7,12,3,10,11,9,0,6,2] [] Required := by
  refine priced 41 [(2,p 0xc98a48c520528e34618828c2),(3,p 0x64c524529024418820c2)] ?_
  decide +kernel

theorem step346833 : Forces 13 101 13 [4,1,0,7,0,3,10,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step249844 : Forces 13 101 12 [4,1,0,7,0,3,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step346830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346831⟩, True.intro⟩, step346832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249845 : Forces 13 101 12 [4,1,0,7,0,3,10,0,9,11,6,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step163192 : Forces 13 101 11 [4,1,0,7,0,3,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step249841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249842⟩, True.intro⟩, step249843⟩, True.intro⟩, True.intro⟩, step249844⟩, True.intro⟩, step249845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249846 : Forces 13 101 12 [4,1,0,7,0,3,0,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249847 : Forces 13 101 12 [4,1,11,7,0,3,0,10,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step249848 : Forces 13 101 12 [4,1,0,7,11,3,0,10,9,0,6,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520a94730939441c834618830c2),(1,p 0xc98a48c520a92730839439c834618828c2)] ?_
  decide +kernel

theorem step346834 : Forces 13 101 13 [4,1,0,7,0,3,11,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346835 : Forces 13 101 13 [4,1,12,7,0,3,11,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step346836 : Forces 13 101 13 [4,1,0,7,12,3,11,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step346837 : Forces 13 101 13 [4,1,0,7,0,3,11,10,9,12,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step249849 : Forces 13 101 12 [4,1,0,7,0,3,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step346834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346835⟩, True.intro⟩, step346836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249850 : Forces 13 101 12 [4,1,0,7,0,3,0,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step163193 : Forces 13 101 11 [4,1,0,7,0,3,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step249846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249847⟩, True.intro⟩, step249848⟩, True.intro⟩, step249849⟩, True.intro⟩, True.intro⟩, step249850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249851 : Forces 13 101 12 [4,1,0,7,0,3,0,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249852 : Forces 13 101 12 [4,1,11,7,0,3,0,0,9,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step249853 : Forces 13 101 12 [4,1,0,7,11,3,0,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step249854 : Forces 13 101 12 [4,1,0,7,0,3,11,0,9,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step346838 : Forces 13 101 13 [4,1,0,7,0,3,0,11,9,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step346839 : Forces 13 101 13 [4,1,12,7,0,3,0,11,9,10,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step346840 : Forces 13 101 13 [4,1,0,7,12,3,0,11,9,10,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step346841 : Forces 13 101 13 [4,1,0,7,0,3,12,11,9,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step249855 : Forces 13 101 12 [4,1,0,7,0,3,0,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step346838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346839⟩, True.intro⟩, step346840⟩, True.intro⟩, step346841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163194 : Forces 13 101 11 [4,1,0,7,0,3,0,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step249851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249852⟩, True.intro⟩, step249853⟩, True.intro⟩, step249854⟩, step249855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97346 : Forces 13 101 10 [4,1,0,7,0,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step163189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163190⟩, True.intro⟩, step163191⟩, True.intro⟩, step163192⟩, step163193⟩, True.intro⟩, step163194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163195 : Forces 13 101 11 [4,1,0,7,0,3,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163196 : Forces 13 101 11 [4,1,10,7,0,3,0,0,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step163197 : Forces 13 101 11 [4,1,0,7,10,3,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step249856 : Forces 13 101 12 [4,1,0,7,0,3,10,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step249857 : Forces 13 101 12 [4,1,11,7,0,3,10,0,0,9,6,2] [] Required := by
  refine priced 8 [(1,p 0xca64a0e21061e3148),(1,p 0x4d321071a2948)] ?_
  decide +kernel

theorem step249858 : Forces 13 101 12 [4,1,0,7,11,3,10,0,0,9,6,2] [] Required := by
  refine priced 5 [(1,p 0x194c841c420c24418818c2)] ?_
  decide +kernel

theorem step346842 : Forces 13 101 13 [4,1,0,7,0,3,10,11,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346843 : Forces 13 101 13 [4,1,12,7,0,3,10,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346844 : Forces 13 101 13 [4,1,0,7,12,3,10,11,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step346845 : Forces 13 101 13 [4,1,0,7,0,3,10,11,12,9,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step249859 : Forces 13 101 12 [4,1,0,7,0,3,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step346842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346843⟩, True.intro⟩, step346844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249860 : Forces 13 101 12 [4,1,0,7,0,3,10,0,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step163198 : Forces 13 101 11 [4,1,0,7,0,3,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step249856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249857⟩, True.intro⟩, step249858⟩, True.intro⟩, True.intro⟩, step249859⟩, step249860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249861 : Forces 13 101 12 [4,1,0,7,0,3,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249862 : Forces 13 101 12 [4,1,11,7,0,3,0,10,0,9,6,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step346846 : Forces 13 101 13 [4,1,0,7,11,3,0,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step346847 : Forces 13 101 13 [4,1,12,7,11,3,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346848 : Forces 13 101 13 [4,1,0,7,11,3,12,10,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step346849 : Forces 13 101 13 [4,1,0,7,11,3,0,10,12,9,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step249863 : Forces 13 101 12 [4,1,0,7,11,3,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step346846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346848⟩, True.intro⟩, step346849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346850 : Forces 13 101 13 [4,1,0,7,0,3,11,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346851 : Forces 13 101 13 [4,1,12,7,0,3,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346852 : Forces 13 101 13 [4,1,0,7,12,3,11,10,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step346853 : Forces 13 101 13 [4,1,0,7,0,3,11,10,12,9,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step249864 : Forces 13 101 12 [4,1,0,7,0,3,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step346850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346851⟩, True.intro⟩, step346852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346854 : Forces 13 101 13 [4,1,0,7,0,3,0,10,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step346855 : Forces 13 101 13 [4,1,12,7,0,3,0,10,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step346856 : Forces 13 101 13 [4,1,0,7,12,3,0,10,11,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step346857 : Forces 13 101 13 [4,1,0,7,0,3,12,10,11,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step249865 : Forces 13 101 12 [4,1,0,7,0,3,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step346854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346855⟩, True.intro⟩, step346856⟩, True.intro⟩, step346857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163199 : Forces 13 101 11 [4,1,0,7,0,3,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step249861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249862⟩, True.intro⟩, step249863⟩, True.intro⟩, step249864⟩, True.intro⟩, step249865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163200 : Forces 13 101 11 [4,1,0,7,0,3,0,0,10,9,6,2] [] Required := by
  refine priced 5 [(1,p 0x55120e61e314824418818c2)] ?_
  decide +kernel

theorem step97347 : Forces 13 101 10 [4,1,0,7,0,3,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step163195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163196⟩, True.intro⟩, step163197⟩, True.intro⟩, step163198⟩, step163199⟩, step163200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47451 : Forces 13 101 9 [4,1,0,7,0,3,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step97341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97342⟩, True.intro⟩, step97343⟩, True.intro⟩, step97344⟩, step97345⟩, step97346⟩, step97347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20691 : Forces 13 101 8 [4,1,0,7,0,3,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47451
  decide +kernel

end Pure13L101
