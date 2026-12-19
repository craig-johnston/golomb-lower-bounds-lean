import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step113255 : Forces 13 101 11 [1,5,9,8,0,0,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step113256 : Forces 13 101 11 [1,5,9,8,10,0,0,2,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x194c94a089a318a),(1,p 0x553252822318c)] ?_
  decide +kernel

theorem step180849 : Forces 13 101 12 [1,5,9,8,0,10,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step180850 : Forces 13 101 12 [1,5,9,8,11,10,0,2,0,0,4,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839441c8),(834,p 0x194c94a041ce)] ?_
  decide +kernel

theorem step180851 : Forces 13 101 12 [1,5,9,8,0,10,11,2,0,0,4,3] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step268684 : Forces 13 101 13 [1,5,9,8,0,10,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step268685 : Forces 13 101 13 [1,5,9,8,12,10,0,2,11,0,4,3] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step268686 : Forces 13 101 13 [1,5,9,8,0,10,12,2,11,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step268687 : Forces 13 101 13 [1,5,9,8,0,10,0,2,11,12,4,3] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step180852 : Forces 13 101 12 [1,5,9,8,0,10,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step268684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268685⟩, True.intro⟩, step268686⟩, True.intro⟩, True.intro⟩, step268687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180853 : Forces 13 101 12 [1,5,9,8,0,10,0,2,0,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step113257 : Forces 13 101 11 [1,5,9,8,0,10,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180850⟩, True.intro⟩, step180851⟩, True.intro⟩, step180852⟩, step180853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113258 : Forces 13 101 11 [1,5,9,8,0,0,10,2,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x32992940949c8962948)] ?_
  decide +kernel

theorem step113259 : Forces 13 101 11 [1,5,9,8,0,0,0,2,10,0,4,3] [] Required := by
  refine priced 9999 [(769,p 0x19314918a41344d18a40a51852882942),(3077,p 0xa52889a294a)] ?_
  decide +kernel

theorem step113260 : Forces 13 101 11 [1,5,9,8,0,0,0,2,0,10,4,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step60715 : Forces 13 101 10 [1,5,9,8,0,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113256⟩, step113257⟩, step113258⟩, True.intro⟩, step113259⟩, step113260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113261 : Forces 13 101 11 [1,5,0,8,9,0,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step180854 : Forces 13 101 12 [1,5,10,8,9,0,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step180855 : Forces 13 101 12 [1,5,10,8,9,11,0,2,0,0,4,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839441c8),(834,p 0x194c94a041ce)] ?_
  decide +kernel

theorem step180856 : Forces 13 101 12 [1,5,10,8,9,0,11,2,0,0,4,3] [] Required := by
  refine priced 5 [(1,p 0xca64a50252722318a),(1,p 0x174c94a0318c)] ?_
  decide +kernel

theorem step180857 : Forces 13 101 12 [1,5,10,8,9,0,0,2,11,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482699062863103186),(1,p 0x294a22318c)] ?_
  decide +kernel

theorem step180858 : Forces 13 101 12 [1,5,10,8,9,0,0,2,0,11,4,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step113262 : Forces 13 101 11 [1,5,10,8,9,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180855⟩, step180856⟩, True.intro⟩, step180857⟩, step180858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180859 : Forces 13 101 12 [1,5,0,8,9,10,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step180860 : Forces 13 101 12 [1,5,11,8,9,10,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step268688 : Forces 13 101 13 [1,5,0,8,9,10,11,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step268689 : Forces 13 101 13 [1,5,12,8,9,10,11,2,0,0,4,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step268690 : Forces 13 101 13 [1,5,0,8,9,10,11,2,12,0,4,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step268691 : Forces 13 101 13 [1,5,0,8,9,10,11,2,0,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step180861 : Forces 13 101 12 [1,5,0,8,9,10,11,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268690⟩, step268691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268692 : Forces 13 101 13 [1,5,0,8,9,10,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step268693 : Forces 13 101 13 [1,5,12,8,9,10,0,2,11,0,4,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step268694 : Forces 13 101 13 [1,5,0,8,9,10,12,2,11,0,4,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step268695 : Forces 13 101 13 [1,5,0,8,9,10,0,2,11,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step180862 : Forces 13 101 12 [1,5,0,8,9,10,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step268692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268694⟩, True.intro⟩, True.intro⟩, step268695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268696 : Forces 13 101 13 [1,5,0,8,9,10,0,2,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268697 : Forces 13 101 13 [1,5,12,8,9,10,0,2,0,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step358120 : Forces 13 101 14 [1,5,0,8,9,10,12,2,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step358121 : Forces 13 101 14 [1,5,13,8,9,10,12,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step358122 : Forces 13 101 14 [1,5,0,8,9,10,12,2,13,11,4,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268698 : Forces 13 101 13 [1,5,0,8,9,10,12,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step358120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268699 : Forces 13 101 13 [1,5,0,8,9,10,0,2,12,11,4,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step180863 : Forces 13 101 12 [1,5,0,8,9,10,0,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step268696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268698⟩, True.intro⟩, step268699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113263 : Forces 13 101 11 [1,5,0,8,9,10,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180861⟩, True.intro⟩, step180862⟩, step180863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180864 : Forces 13 101 12 [1,5,0,8,9,0,10,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step180865 : Forces 13 101 12 [1,5,11,8,9,0,10,2,0,0,4,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step358123 : Forces 13 101 14 [1,5,0,8,9,11,10,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step358124 : Forces 13 101 14 [1,5,13,8,9,11,10,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step358125 : Forces 13 101 14 [1,5,0,8,9,11,10,2,13,0,4,3] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step358126 : Forces 13 101 14 [1,5,0,8,9,11,10,2,0,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step268700 : Forces 13 101 13 [1,5,0,8,9,11,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358125⟩, step358126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180866 : Forces 13 101 12 [1,5,0,8,9,11,10,2,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step268700
  decide +kernel

theorem step408436 : Forces 13 101 15 [1,5,0,8,9,0,10,2,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step434031 : Forces 13 101 16 [1,5,14,8,9,0,10,2,11,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step434032 : Forces 13 101 16 [1,5,14,8,9,15,10,2,11,0,4,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step434033 : Forces 13 101 16 [1,5,14,8,9,0,10,2,11,15,4,3] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step408437 : Forces 13 101 15 [1,5,14,8,9,0,10,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step434031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408438 : Forces 13 101 15 [1,5,0,8,9,14,10,2,11,0,4,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step408439 : Forces 13 101 15 [1,5,0,8,9,0,10,2,11,14,4,3] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step358127 : Forces 13 101 14 [1,5,0,8,9,0,10,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step408436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408437⟩, True.intro⟩, True.intro⟩, step408438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268701 : Forces 13 101 13 [1,5,0,8,9,0,10,2,11,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358127
  decide +kernel

theorem step180867 : Forces 13 101 12 [1,5,0,8,9,0,10,2,11,0,4,3] [] Required := by
  refine advance 6 8 ?_ step268701
  decide +kernel

theorem step358128 : Forces 13 101 14 [1,5,0,8,9,0,10,2,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step358129 : Forces 13 101 14 [1,5,13,8,9,0,10,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step408440 : Forces 13 101 15 [1,5,0,8,9,13,10,2,0,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408441 : Forces 13 101 15 [1,5,14,8,9,13,10,2,0,11,4,3] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step408442 : Forces 13 101 15 [1,5,0,8,9,13,10,2,14,11,4,3] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step358130 : Forces 13 101 14 [1,5,0,8,9,13,10,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step408440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358131 : Forces 13 101 14 [1,5,0,8,9,0,10,2,13,11,4,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268702 : Forces 13 101 13 [1,5,0,8,9,0,10,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step358128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358129⟩, True.intro⟩, True.intro⟩, step358130⟩, True.intro⟩, True.intro⟩, step358131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180868 : Forces 13 101 12 [1,5,0,8,9,0,10,2,0,11,4,3] [] Required := by
  refine advance 6 8 ?_ step268702
  decide +kernel

theorem step113264 : Forces 13 101 11 [1,5,0,8,9,0,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180865⟩, True.intro⟩, True.intro⟩, step180866⟩, True.intro⟩, True.intro⟩, step180867⟩, step180868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180869 : Forces 13 101 12 [1,5,0,8,9,0,0,2,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step180870 : Forces 13 101 12 [1,5,11,8,9,0,0,2,10,0,4,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step358132 : Forces 13 101 14 [1,5,0,8,9,11,0,2,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358133 : Forces 13 101 14 [1,5,13,8,9,11,0,2,10,0,4,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step358134 : Forces 13 101 14 [1,5,0,8,9,11,13,2,10,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step358135 : Forces 13 101 14 [1,5,0,8,9,11,0,2,10,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step268703 : Forces 13 101 13 [1,5,0,8,9,11,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step358132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358134⟩, True.intro⟩, True.intro⟩, step358135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180871 : Forces 13 101 12 [1,5,0,8,9,11,0,2,10,0,4,3] [] Required := by
  refine advance 7 9 ?_ step268703
  decide +kernel

theorem step180872 : Forces 13 101 12 [1,5,0,8,9,0,11,2,10,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step180873 : Forces 13 101 12 [1,5,0,8,9,0,0,2,10,11,4,3] [] Required := by
  refine priced 9999 [(667,p 0x134c831439882c518828c2),(666,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step113265 : Forces 13 101 11 [1,5,0,8,9,0,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step180869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180870⟩, True.intro⟩, True.intro⟩, step180871⟩, step180872⟩, True.intro⟩, True.intro⟩, step180873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113266 : Forces 13 101 11 [1,5,0,8,9,0,0,2,0,10,4,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step60716 : Forces 13 101 10 [1,5,0,8,9,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113262⟩, True.intro⟩, True.intro⟩, step113263⟩, step113264⟩, True.intro⟩, step113265⟩, step113266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113267 : Forces 13 101 11 [1,5,0,8,0,9,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180874 : Forces 13 101 12 [1,5,10,8,0,9,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step268704 : Forces 13 101 13 [1,5,10,8,11,9,0,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step268705 : Forces 13 101 13 [1,5,10,8,11,9,12,2,0,0,4,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step268706 : Forces 13 101 13 [1,5,10,8,11,9,0,2,12,0,4,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step268707 : Forces 13 101 13 [1,5,10,8,11,9,0,2,0,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step180875 : Forces 13 101 12 [1,5,10,8,11,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268705⟩, True.intro⟩, step268706⟩, step268707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180876 : Forces 13 101 12 [1,5,10,8,0,9,11,2,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step268708 : Forces 13 101 13 [1,5,10,8,0,9,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step408443 : Forces 13 101 15 [1,5,10,8,12,9,0,2,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408444 : Forces 13 101 15 [1,5,10,8,12,9,14,2,11,0,4,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step408445 : Forces 13 101 15 [1,5,10,8,12,9,0,2,11,14,4,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step358136 : Forces 13 101 14 [1,5,10,8,12,9,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step408443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408444⟩, True.intro⟩, True.intro⟩, step408445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268709 : Forces 13 101 13 [1,5,10,8,12,9,0,2,11,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358136
  decide +kernel

theorem step268710 : Forces 13 101 13 [1,5,10,8,0,9,12,2,11,0,4,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step268711 : Forces 13 101 13 [1,5,10,8,0,9,0,2,11,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step180877 : Forces 13 101 12 [1,5,10,8,0,9,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step268708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268709⟩, True.intro⟩, step268710⟩, True.intro⟩, True.intro⟩, step268711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180878 : Forces 13 101 12 [1,5,10,8,0,9,0,2,0,11,4,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step113268 : Forces 13 101 11 [1,5,10,8,0,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180875⟩, True.intro⟩, step180876⟩, True.intro⟩, step180877⟩, step180878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180879 : Forces 13 101 12 [1,5,0,8,10,9,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step180880 : Forces 13 101 12 [1,5,11,8,10,9,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step268712 : Forces 13 101 13 [1,5,0,8,10,9,11,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step268713 : Forces 13 101 13 [1,5,12,8,10,9,11,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step268714 : Forces 13 101 13 [1,5,0,8,10,9,11,2,12,0,4,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step268715 : Forces 13 101 13 [1,5,0,8,10,9,11,2,0,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step180881 : Forces 13 101 12 [1,5,0,8,10,9,11,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268714⟩, step268715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268716 : Forces 13 101 13 [1,5,0,8,10,9,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step268717 : Forces 13 101 13 [1,5,12,8,10,9,0,2,11,0,4,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step268718 : Forces 13 101 13 [1,5,0,8,10,9,12,2,11,0,4,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step268719 : Forces 13 101 13 [1,5,0,8,10,9,0,2,11,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step180882 : Forces 13 101 12 [1,5,0,8,10,9,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step268716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268718⟩, True.intro⟩, True.intro⟩, step268719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180883 : Forces 13 101 12 [1,5,0,8,10,9,0,2,0,11,4,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step113269 : Forces 13 101 11 [1,5,0,8,10,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180881⟩, True.intro⟩, step180882⟩, step180883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180884 : Forces 13 101 12 [1,5,0,8,0,9,10,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step180885 : Forces 13 101 12 [1,5,11,8,0,9,10,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step180886 : Forces 13 101 12 [1,5,0,8,11,9,10,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step408446 : Forces 13 101 15 [1,5,0,8,0,9,10,2,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step408447 : Forces 13 101 15 [1,5,14,8,0,9,10,2,11,0,4,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step408448 : Forces 13 101 15 [1,5,0,8,14,9,10,2,11,0,4,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step408449 : Forces 13 101 15 [1,5,0,8,0,9,10,2,11,14,4,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step358137 : Forces 13 101 14 [1,5,0,8,0,9,10,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step408446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408447⟩, True.intro⟩, step408448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268720 : Forces 13 101 13 [1,5,0,8,0,9,10,2,11,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358137
  decide +kernel

theorem step180887 : Forces 13 101 12 [1,5,0,8,0,9,10,2,11,0,4,3] [] Required := by
  refine advance 6 8 ?_ step268720
  decide +kernel

theorem step358138 : Forces 13 101 14 [1,5,0,8,0,9,10,2,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step358139 : Forces 13 101 14 [1,5,13,8,0,9,10,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step358140 : Forces 13 101 14 [1,5,0,8,13,9,10,2,0,11,4,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step358141 : Forces 13 101 14 [1,5,0,8,0,9,10,2,13,11,4,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268721 : Forces 13 101 13 [1,5,0,8,0,9,10,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step358138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358139⟩, True.intro⟩, step358140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180888 : Forces 13 101 12 [1,5,0,8,0,9,10,2,0,11,4,3] [] Required := by
  refine advance 6 8 ?_ step268721
  decide +kernel

theorem step113270 : Forces 13 101 11 [1,5,0,8,0,9,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step180884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180885⟩, True.intro⟩, step180886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180887⟩, step180888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180889 : Forces 13 101 12 [1,5,0,8,0,9,0,2,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step358142 : Forces 13 101 14 [1,5,11,8,0,9,0,2,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step408450 : Forces 13 101 15 [1,5,11,8,13,9,0,2,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408451 : Forces 13 101 15 [1,5,11,8,13,9,14,2,10,0,4,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step408452 : Forces 13 101 15 [1,5,11,8,13,9,0,2,10,14,4,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step358143 : Forces 13 101 14 [1,5,11,8,13,9,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step408450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408451⟩, True.intro⟩, True.intro⟩, step408452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358144 : Forces 13 101 14 [1,5,11,8,0,9,13,2,10,0,4,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step358145 : Forces 13 101 14 [1,5,11,8,0,9,0,2,10,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step268722 : Forces 13 101 13 [1,5,11,8,0,9,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step358142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358143⟩, True.intro⟩, step358144⟩, True.intro⟩, True.intro⟩, step358145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180890 : Forces 13 101 12 [1,5,11,8,0,9,0,2,10,0,4,3] [] Required := by
  refine advance 7 9 ?_ step268722
  decide +kernel

theorem step358146 : Forces 13 101 14 [1,5,0,8,11,9,0,2,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358147 : Forces 13 101 14 [1,5,13,8,11,9,0,2,10,0,4,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step408453 : Forces 13 101 15 [1,5,0,8,11,9,13,2,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408454 : Forces 13 101 15 [1,5,14,8,11,9,13,2,10,0,4,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step408455 : Forces 13 101 15 [1,5,0,8,11,9,13,2,10,14,4,3] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step358148 : Forces 13 101 14 [1,5,0,8,11,9,13,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step408453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358149 : Forces 13 101 14 [1,5,0,8,11,9,0,2,10,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step268723 : Forces 13 101 13 [1,5,0,8,11,9,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step358146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358148⟩, True.intro⟩, True.intro⟩, step358149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180891 : Forces 13 101 12 [1,5,0,8,11,9,0,2,10,0,4,3] [] Required := by
  refine advance 7 9 ?_ step268723
  decide +kernel

theorem step408456 : Forces 13 101 15 [1,5,0,8,0,9,11,2,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step408457 : Forces 13 101 15 [1,5,14,8,0,9,11,2,10,0,4,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step408458 : Forces 13 101 15 [1,5,0,8,14,9,11,2,10,0,4,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step408459 : Forces 13 101 15 [1,5,0,8,0,9,11,2,10,14,4,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step358150 : Forces 13 101 14 [1,5,0,8,0,9,11,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step408456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408457⟩, True.intro⟩, step408458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268724 : Forces 13 101 13 [1,5,0,8,0,9,11,2,10,0,4,3] [] Required := by
  refine advance 6 8 ?_ step358150
  decide +kernel

theorem step180892 : Forces 13 101 12 [1,5,0,8,0,9,11,2,10,0,4,3] [] Required := by
  refine advance 7 9 ?_ step268724
  decide +kernel

theorem step180893 : Forces 13 101 12 [1,5,0,8,0,9,0,2,10,11,4,3] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step113271 : Forces 13 101 11 [1,5,0,8,0,9,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step180889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180890⟩, True.intro⟩, step180891⟩, True.intro⟩, step180892⟩, True.intro⟩, True.intro⟩, step180893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180894 : Forces 13 101 12 [1,5,0,8,0,9,0,2,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180895 : Forces 13 101 12 [1,5,11,8,0,9,0,2,0,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step268725 : Forces 13 101 13 [1,5,0,8,11,9,0,2,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268726 : Forces 13 101 13 [1,5,12,8,11,9,0,2,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step268727 : Forces 13 101 13 [1,5,0,8,11,9,12,2,0,10,4,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step268728 : Forces 13 101 13 [1,5,0,8,11,9,0,2,12,10,4,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180896 : Forces 13 101 12 [1,5,0,8,11,9,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step268725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268727⟩, True.intro⟩, step268728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268729 : Forces 13 101 13 [1,5,0,8,0,9,11,2,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step268730 : Forces 13 101 13 [1,5,12,8,0,9,11,2,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step268731 : Forces 13 101 13 [1,5,0,8,12,9,11,2,0,10,4,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step268732 : Forces 13 101 13 [1,5,0,8,0,9,11,2,12,10,4,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180897 : Forces 13 101 12 [1,5,0,8,0,9,11,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step268729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268730⟩, True.intro⟩, step268731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180898 : Forces 13 101 12 [1,5,0,8,0,9,0,2,11,10,4,3] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step113272 : Forces 13 101 11 [1,5,0,8,0,9,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step180894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180895⟩, True.intro⟩, step180896⟩, True.intro⟩, step180897⟩, True.intro⟩, step180898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60717 : Forces 13 101 10 [1,5,0,8,0,9,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113268⟩, True.intro⟩, step113269⟩, True.intro⟩, step113270⟩, True.intro⟩, step113271⟩, step113272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113273 : Forces 13 101 11 [1,5,0,8,0,0,9,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step113274 : Forces 13 101 11 [1,5,10,8,0,0,9,2,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x32992940949c8962948)] ?_
  decide +kernel

theorem step268733 : Forces 13 101 13 [1,5,0,8,10,0,9,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step268734 : Forces 13 101 13 [1,5,12,8,10,0,9,2,0,0,4,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step358151 : Forces 13 101 14 [1,5,0,8,10,12,9,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step358152 : Forces 13 101 14 [1,5,13,8,10,12,9,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step408460 : Forces 13 101 15 [1,5,0,8,10,12,9,2,13,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408461 : Forces 13 101 15 [1,5,14,8,10,12,9,2,13,0,4,3] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step408462 : Forces 13 101 15 [1,5,0,8,10,12,9,2,13,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step358153 : Forces 13 101 14 [1,5,0,8,10,12,9,2,13,0,4,3] [] Required := by
  refine splitGap ?_ step408460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408463 : Forces 13 101 15 [1,5,0,8,10,12,9,2,0,13,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408464 : Forces 13 101 15 [1,5,14,8,10,12,9,2,0,13,4,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step408465 : Forces 13 101 15 [1,5,0,8,10,12,9,2,14,13,4,3] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step358154 : Forces 13 101 14 [1,5,0,8,10,12,9,2,0,13,4,3] [] Required := by
  refine splitGap ?_ step408463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268735 : Forces 13 101 13 [1,5,0,8,10,12,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358153⟩, step358154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358155 : Forces 13 101 14 [1,5,0,8,10,0,9,2,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step358156 : Forces 13 101 14 [1,5,13,8,10,0,9,2,12,0,4,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step358157 : Forces 13 101 14 [1,5,0,8,10,13,9,2,12,0,4,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step358158 : Forces 13 101 14 [1,5,0,8,10,0,9,2,12,13,4,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step268736 : Forces 13 101 13 [1,5,0,8,10,0,9,2,12,0,4,3] [] Required := by
  refine splitGap ?_ step358155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358156⟩, True.intro⟩, True.intro⟩, step358157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358159 : Forces 13 101 14 [1,5,0,8,10,0,9,2,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step358160 : Forces 13 101 14 [1,5,13,8,10,0,9,2,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step408466 : Forces 13 101 15 [1,5,0,8,10,13,9,2,0,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408467 : Forces 13 101 15 [1,5,14,8,10,13,9,2,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step408468 : Forces 13 101 15 [1,5,0,8,10,13,9,2,14,12,4,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step358161 : Forces 13 101 14 [1,5,0,8,10,13,9,2,0,12,4,3] [] Required := by
  refine splitGap ?_ step408466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358162 : Forces 13 101 14 [1,5,0,8,10,0,9,2,13,12,4,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step268737 : Forces 13 101 13 [1,5,0,8,10,0,9,2,0,12,4,3] [] Required := by
  refine splitGap ?_ step358159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358160⟩, True.intro⟩, True.intro⟩, step358161⟩, True.intro⟩, True.intro⟩, step358162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180899 : Forces 13 101 12 [1,5,0,8,10,0,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268734⟩, True.intro⟩, True.intro⟩, step268735⟩, True.intro⟩, True.intro⟩, step268736⟩, step268737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113275 : Forces 13 101 11 [1,5,0,8,10,0,9,2,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step180899
  decide +kernel

theorem step268738 : Forces 13 101 13 [1,5,0,8,0,10,9,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step268739 : Forces 13 101 13 [1,5,12,8,0,10,9,2,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step358163 : Forces 13 101 14 [1,5,0,8,12,10,9,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step358164 : Forces 13 101 14 [1,5,13,8,12,10,9,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step408469 : Forces 13 101 15 [1,5,0,8,12,10,9,2,13,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408470 : Forces 13 101 15 [1,5,14,8,12,10,9,2,13,0,4,3] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step408471 : Forces 13 101 15 [1,5,0,8,12,10,9,2,13,14,4,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step358165 : Forces 13 101 14 [1,5,0,8,12,10,9,2,13,0,4,3] [] Required := by
  refine splitGap ?_ step408469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358166 : Forces 13 101 14 [1,5,0,8,12,10,9,2,0,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step268740 : Forces 13 101 13 [1,5,0,8,12,10,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358165⟩, step358166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358167 : Forces 13 101 14 [1,5,0,8,0,10,9,2,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step358168 : Forces 13 101 14 [1,5,13,8,0,10,9,2,12,0,4,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step358169 : Forces 13 101 14 [1,5,0,8,13,10,9,2,12,0,4,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step358170 : Forces 13 101 14 [1,5,0,8,0,10,9,2,12,13,4,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step268741 : Forces 13 101 13 [1,5,0,8,0,10,9,2,12,0,4,3] [] Required := by
  refine splitGap ?_ step358167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358168⟩, True.intro⟩, step358169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268742 : Forces 13 101 13 [1,5,0,8,0,10,9,2,0,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step180900 : Forces 13 101 12 [1,5,0,8,0,10,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268739⟩, True.intro⟩, step268740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268741⟩, step268742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113276 : Forces 13 101 11 [1,5,0,8,0,10,9,2,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step180900
  decide +kernel

theorem step113277 : Forces 13 101 11 [1,5,0,8,0,0,9,2,10,0,4,3] [] Required := by
  refine priced 9997 [(476,p 0x19314918a40b51c9a231482c518828c2),(476,p 0x19314918a40a51c9a231482c418820c2),(2381,p 0x34529418c6)] ?_
  decide +kernel

theorem step268743 : Forces 13 101 13 [1,5,0,8,0,0,9,2,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step268744 : Forces 13 101 13 [1,5,12,8,0,0,9,2,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step358171 : Forces 13 101 14 [1,5,0,8,12,0,9,2,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step434034 : Forces 13 101 16 [1,5,13,8,12,0,9,2,0,10,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step434035 : Forces 13 101 16 [1,5,13,8,12,15,9,2,0,10,4,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step434036 : Forces 13 101 16 [1,5,13,8,12,0,9,2,15,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408472 : Forces 13 101 15 [1,5,13,8,12,0,9,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step434034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434035⟩, True.intro⟩, True.intro⟩, step434036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358172 : Forces 13 101 14 [1,5,13,8,12,0,9,2,0,10,4,3] [] Required := by
  refine advance 9 11 ?_ step408472
  decide +kernel

theorem step434037 : Forces 13 101 16 [1,5,0,8,12,13,9,2,0,10,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434038 : Forces 13 101 16 [1,5,15,8,12,13,9,2,0,10,4,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step434039 : Forces 13 101 16 [1,5,0,8,12,13,9,2,15,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408473 : Forces 13 101 15 [1,5,0,8,12,13,9,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step434037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358173 : Forces 13 101 14 [1,5,0,8,12,13,9,2,0,10,4,3] [] Required := by
  refine advance 9 11 ?_ step408473
  decide +kernel

theorem step358174 : Forces 13 101 14 [1,5,0,8,12,0,9,2,13,10,4,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step268745 : Forces 13 101 13 [1,5,0,8,12,0,9,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step358171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358172⟩, True.intro⟩, True.intro⟩, step358173⟩, True.intro⟩, True.intro⟩, step358174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358175 : Forces 13 101 14 [1,5,0,8,0,12,9,2,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step358176 : Forces 13 101 14 [1,5,13,8,0,12,9,2,0,10,4,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step358177 : Forces 13 101 14 [1,5,0,8,13,12,9,2,0,10,4,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step358178 : Forces 13 101 14 [1,5,0,8,0,12,9,2,13,10,4,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step268746 : Forces 13 101 13 [1,5,0,8,0,12,9,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step358175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358176⟩, True.intro⟩, step358177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268747 : Forces 13 101 13 [1,5,0,8,0,0,9,2,12,10,4,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180901 : Forces 13 101 12 [1,5,0,8,0,0,9,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step268743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268744⟩, True.intro⟩, step268745⟩, step268746⟩, True.intro⟩, True.intro⟩, step268747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113278 : Forces 13 101 11 [1,5,0,8,0,0,9,2,0,10,4,3] [] Required := by
  refine advance 6 8 ?_ step180901
  decide +kernel

theorem step60718 : Forces 13 101 10 [1,5,0,8,0,0,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113274⟩, True.intro⟩, step113275⟩, step113276⟩, True.intro⟩, True.intro⟩, step113277⟩, step113278⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
