import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step152403 : Forces 13 101 11 [1,7,0,6,9,0,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step232931 : Forces 13 101 12 [1,7,10,6,9,0,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step232932 : Forces 13 101 12 [1,7,10,6,9,11,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x1964c4a0992730839439c8),(476,p 0x1964c4a0990730839439c8),(477,p 0x65325282241cc)] ?_
  decide +kernel

theorem step232933 : Forces 13 101 12 [1,7,10,6,9,0,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step232934 : Forces 13 101 12 [1,7,10,6,9,0,0,4,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step232935 : Forces 13 101 12 [1,7,10,6,9,0,0,4,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step152404 : Forces 13 101 11 [1,7,10,6,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232932⟩, step232933⟩, True.intro⟩, step232934⟩, step232935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232936 : Forces 13 101 12 [1,7,0,6,9,10,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step232937 : Forces 13 101 12 [1,7,11,6,9,10,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step232938 : Forces 13 101 12 [1,7,0,6,9,10,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step232939 : Forces 13 101 12 [1,7,0,6,9,10,0,4,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step327718 : Forces 13 101 13 [1,7,0,6,9,10,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step327719 : Forces 13 101 13 [1,7,12,6,9,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step327720 : Forces 13 101 13 [1,7,0,6,9,10,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step327721 : Forces 13 101 13 [1,7,0,6,9,10,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step232940 : Forces 13 101 12 [1,7,0,6,9,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step327718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327720⟩, True.intro⟩, step327721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152405 : Forces 13 101 11 [1,7,0,6,9,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232938⟩, True.intro⟩, step232939⟩, step232940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232941 : Forces 13 101 12 [1,7,0,6,9,0,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step327722 : Forces 13 101 13 [1,7,11,6,9,0,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step327723 : Forces 13 101 13 [1,7,11,6,9,12,10,4,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step327724 : Forces 13 101 13 [1,7,11,6,9,0,10,4,12,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step327725 : Forces 13 101 13 [1,7,11,6,9,0,10,4,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232942 : Forces 13 101 12 [1,7,11,6,9,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327723⟩, True.intro⟩, True.intro⟩, step327724⟩, step327725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327726 : Forces 13 101 13 [1,7,0,6,9,11,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327727 : Forces 13 101 13 [1,7,12,6,9,11,10,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step327728 : Forces 13 101 13 [1,7,0,6,9,11,10,4,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step327729 : Forces 13 101 13 [1,7,0,6,9,11,10,4,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step232943 : Forces 13 101 12 [1,7,0,6,9,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327728⟩, step327729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232944 : Forces 13 101 12 [1,7,0,6,9,0,10,4,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step232945 : Forces 13 101 12 [1,7,0,6,9,0,10,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152406 : Forces 13 101 11 [1,7,0,6,9,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232942⟩, True.intro⟩, True.intro⟩, step232943⟩, True.intro⟩, True.intro⟩, step232944⟩, step232945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232946 : Forces 13 101 12 [1,7,0,6,9,0,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step327730 : Forces 13 101 13 [1,7,11,6,9,0,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step327731 : Forces 13 101 13 [1,7,11,6,9,12,0,4,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step327732 : Forces 13 101 13 [1,7,11,6,9,0,12,4,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step327733 : Forces 13 101 13 [1,7,11,6,9,0,0,4,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232947 : Forces 13 101 12 [1,7,11,6,9,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327731⟩, step327732⟩, True.intro⟩, True.intro⟩, step327733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327734 : Forces 13 101 13 [1,7,0,6,9,11,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327735 : Forces 13 101 13 [1,7,12,6,9,11,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step327736 : Forces 13 101 13 [1,7,0,6,9,11,12,4,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step327737 : Forces 13 101 13 [1,7,0,6,9,11,0,4,10,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step232948 : Forces 13 101 12 [1,7,0,6,9,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327736⟩, True.intro⟩, True.intro⟩, step327737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232949 : Forces 13 101 12 [1,7,0,6,9,0,11,4,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step232950 : Forces 13 101 12 [1,7,0,6,9,0,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152407 : Forces 13 101 11 [1,7,0,6,9,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232947⟩, True.intro⟩, True.intro⟩, step232948⟩, step232949⟩, True.intro⟩, True.intro⟩, step232950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152408 : Forces 13 101 11 [1,7,0,6,9,0,0,4,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step89573 : Forces 13 101 10 [1,7,0,6,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152404⟩, True.intro⟩, True.intro⟩, step152405⟩, step152406⟩, True.intro⟩, step152407⟩, step152408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152409 : Forces 13 101 11 [1,7,0,6,0,9,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step232951 : Forces 13 101 12 [1,7,10,6,0,9,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step232952 : Forces 13 101 12 [1,7,10,6,11,9,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step232953 : Forces 13 101 12 [1,7,10,6,0,9,11,4,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step327738 : Forces 13 101 13 [1,7,10,6,0,9,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step327739 : Forces 13 101 13 [1,7,10,6,12,9,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step327740 : Forces 13 101 13 [1,7,10,6,0,9,12,4,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step327741 : Forces 13 101 13 [1,7,10,6,0,9,0,4,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232954 : Forces 13 101 12 [1,7,10,6,0,9,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327739⟩, True.intro⟩, step327740⟩, True.intro⟩, True.intro⟩, step327741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232955 : Forces 13 101 12 [1,7,10,6,0,9,0,4,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step152410 : Forces 13 101 11 [1,7,10,6,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232952⟩, True.intro⟩, step232953⟩, True.intro⟩, step232954⟩, step232955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232956 : Forces 13 101 12 [1,7,0,6,10,9,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step232957 : Forces 13 101 12 [1,7,11,6,10,9,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step327742 : Forces 13 101 13 [1,7,0,6,10,9,11,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327743 : Forces 13 101 13 [1,7,12,6,10,9,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step327744 : Forces 13 101 13 [1,7,0,6,10,9,11,4,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step327745 : Forces 13 101 13 [1,7,0,6,10,9,11,4,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step232958 : Forces 13 101 12 [1,7,0,6,10,9,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327744⟩, step327745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327746 : Forces 13 101 13 [1,7,0,6,10,9,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327747 : Forces 13 101 13 [1,7,12,6,10,9,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step327748 : Forces 13 101 13 [1,7,0,6,10,9,12,4,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step327749 : Forces 13 101 13 [1,7,0,6,10,9,0,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232959 : Forces 13 101 12 [1,7,0,6,10,9,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327748⟩, True.intro⟩, True.intro⟩, step327749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232960 : Forces 13 101 12 [1,7,0,6,10,9,0,4,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step152411 : Forces 13 101 11 [1,7,0,6,10,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232958⟩, True.intro⟩, step232959⟩, step232960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232961 : Forces 13 101 12 [1,7,0,6,0,9,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step232962 : Forces 13 101 12 [1,7,11,6,0,9,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step327750 : Forces 13 101 13 [1,7,0,6,11,9,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327751 : Forces 13 101 13 [1,7,12,6,11,9,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step327752 : Forces 13 101 13 [1,7,0,6,11,9,10,4,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step327753 : Forces 13 101 13 [1,7,0,6,11,9,10,4,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232963 : Forces 13 101 12 [1,7,0,6,11,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327752⟩, step327753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327754 : Forces 13 101 13 [1,7,0,6,0,9,10,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327755 : Forces 13 101 13 [1,7,12,6,0,9,10,4,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step393739 : Forces 13 101 14 [1,7,0,6,12,9,10,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393740 : Forces 13 101 14 [1,7,13,6,12,9,10,4,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step393741 : Forces 13 101 14 [1,7,0,6,12,9,10,4,11,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step327756 : Forces 13 101 13 [1,7,0,6,12,9,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327757 : Forces 13 101 13 [1,7,0,6,0,9,10,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232964 : Forces 13 101 12 [1,7,0,6,0,9,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327755⟩, True.intro⟩, step327756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232965 : Forces 13 101 12 [1,7,0,6,0,9,10,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152412 : Forces 13 101 11 [1,7,0,6,0,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232962⟩, True.intro⟩, step232963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232964⟩, step232965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232966 : Forces 13 101 12 [1,7,0,6,0,9,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step327758 : Forces 13 101 13 [1,7,11,6,0,9,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step327759 : Forces 13 101 13 [1,7,11,6,12,9,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step327760 : Forces 13 101 13 [1,7,11,6,0,9,12,4,10,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step327761 : Forces 13 101 13 [1,7,11,6,0,9,0,4,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232967 : Forces 13 101 12 [1,7,11,6,0,9,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327759⟩, True.intro⟩, step327760⟩, True.intro⟩, True.intro⟩, step327761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327762 : Forces 13 101 13 [1,7,0,6,11,9,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327763 : Forces 13 101 13 [1,7,12,6,11,9,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step327764 : Forces 13 101 13 [1,7,0,6,11,9,12,4,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step327765 : Forces 13 101 13 [1,7,0,6,11,9,0,4,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232968 : Forces 13 101 12 [1,7,0,6,11,9,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327764⟩, True.intro⟩, True.intro⟩, step327765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327766 : Forces 13 101 13 [1,7,0,6,0,9,11,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327767 : Forces 13 101 13 [1,7,12,6,0,9,11,4,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step393742 : Forces 13 101 14 [1,7,0,6,12,9,11,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step393743 : Forces 13 101 14 [1,7,13,6,12,9,11,4,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step393744 : Forces 13 101 14 [1,7,0,6,12,9,11,4,10,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step327768 : Forces 13 101 13 [1,7,0,6,12,9,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327769 : Forces 13 101 13 [1,7,0,6,0,9,11,4,10,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step232969 : Forces 13 101 12 [1,7,0,6,0,9,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327767⟩, True.intro⟩, step327768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232970 : Forces 13 101 12 [1,7,0,6,0,9,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152413 : Forces 13 101 11 [1,7,0,6,0,9,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232967⟩, True.intro⟩, step232968⟩, True.intro⟩, step232969⟩, True.intro⟩, True.intro⟩, step232970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232971 : Forces 13 101 12 [1,7,0,6,0,9,0,4,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step327770 : Forces 13 101 13 [1,7,11,6,0,9,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step327771 : Forces 13 101 13 [1,7,11,6,12,9,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step327772 : Forces 13 101 13 [1,7,11,6,0,9,12,4,0,10,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step327773 : Forces 13 101 13 [1,7,11,6,0,9,0,4,12,10,3,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step232972 : Forces 13 101 12 [1,7,11,6,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step327770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327771⟩, True.intro⟩, step327772⟩, True.intro⟩, step327773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327774 : Forces 13 101 13 [1,7,0,6,11,9,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step327775 : Forces 13 101 13 [1,7,12,6,11,9,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step427962 : Forces 13 101 15 [1,7,0,6,11,9,12,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step427963 : Forces 13 101 15 [1,7,14,6,11,9,12,4,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step450987 : Forces 13 101 20 [1,7,0,6,11,9,12,4,14,10,3,2] [19] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450988 : Forces 13 101 20 [1,7,19,6,11,9,12,4,14,10,3,2] [] Required := by
  refine collision 0 3 8 11 27 ?_
  decide +kernel

theorem step450854 : Forces 13 101 19 [1,7,0,6,11,9,12,4,14,10,3,2] [] Required := by
  refine splitGap ?_ step450987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450421 : Forces 13 101 18 [1,7,0,6,11,9,12,4,14,10,3,2] [] Required := by
  refine advance 7 9 ?_ step450854
  decide +kernel

theorem step448800 : Forces 13 101 17 [1,7,0,6,11,9,12,4,14,10,3,2] [] Required := by
  refine advance 3 5 ?_ step450421
  decide +kernel

theorem step442865 : Forces 13 101 16 [1,7,0,6,11,9,12,4,14,10,3,2] [] Required := by
  refine advance 6 8 ?_ step448800
  decide +kernel

theorem step427964 : Forces 13 101 15 [1,7,0,6,11,9,12,4,14,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442865
  decide +kernel

theorem step393745 : Forces 13 101 14 [1,7,0,6,11,9,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step427962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327776 : Forces 13 101 13 [1,7,0,6,11,9,12,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393745
  decide +kernel

theorem step327777 : Forces 13 101 13 [1,7,0,6,11,9,0,4,12,10,3,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step232973 : Forces 13 101 12 [1,7,0,6,11,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step327774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327776⟩, True.intro⟩, step327777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232974 : Forces 13 101 12 [1,7,0,6,0,9,11,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step232975 : Forces 13 101 12 [1,7,0,6,0,9,0,4,11,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step152414 : Forces 13 101 11 [1,7,0,6,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step232971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232972⟩, True.intro⟩, step232973⟩, True.intro⟩, step232974⟩, True.intro⟩, step232975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89574 : Forces 13 101 10 [1,7,0,6,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152410⟩, True.intro⟩, step152411⟩, True.intro⟩, step152412⟩, True.intro⟩, step152413⟩, step152414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152415 : Forces 13 101 11 [1,7,0,6,0,0,9,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step232976 : Forces 13 101 12 [1,7,10,6,0,0,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step232977 : Forces 13 101 12 [1,7,10,6,11,0,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step232978 : Forces 13 101 12 [1,7,10,6,0,11,9,4,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step232979 : Forces 13 101 12 [1,7,10,6,0,0,9,4,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step232980 : Forces 13 101 12 [1,7,10,6,0,0,9,4,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step152416 : Forces 13 101 11 [1,7,10,6,0,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232977⟩, step232978⟩, True.intro⟩, True.intro⟩, step232979⟩, step232980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232981 : Forces 13 101 12 [1,7,0,6,10,0,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step327778 : Forces 13 101 13 [1,7,11,6,10,0,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step327779 : Forces 13 101 13 [1,7,11,6,10,12,9,4,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step327780 : Forces 13 101 13 [1,7,11,6,10,0,9,4,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step327781 : Forces 13 101 13 [1,7,11,6,10,0,9,4,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232982 : Forces 13 101 12 [1,7,11,6,10,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327779⟩, True.intro⟩, True.intro⟩, step327780⟩, step327781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327782 : Forces 13 101 13 [1,7,0,6,10,11,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327783 : Forces 13 101 13 [1,7,12,6,10,11,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step327784 : Forces 13 101 13 [1,7,0,6,10,11,9,4,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step427965 : Forces 13 101 15 [1,7,0,6,10,11,9,4,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step427966 : Forces 13 101 15 [1,7,14,6,10,11,9,4,0,12,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step427967 : Forces 13 101 15 [1,7,0,6,10,11,9,4,14,12,3,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step393746 : Forces 13 101 14 [1,7,0,6,10,11,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step427965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327785 : Forces 13 101 13 [1,7,0,6,10,11,9,4,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step393746
  decide +kernel

theorem step232983 : Forces 13 101 12 [1,7,0,6,10,11,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327784⟩, step327785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327786 : Forces 13 101 13 [1,7,0,6,10,0,9,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step427968 : Forces 13 101 15 [1,7,12,6,10,0,9,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427969 : Forces 13 101 15 [1,7,12,6,10,14,9,4,11,0,3,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step427970 : Forces 13 101 15 [1,7,12,6,10,0,9,4,11,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step393747 : Forces 13 101 14 [1,7,12,6,10,0,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step427968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327787 : Forces 13 101 13 [1,7,12,6,10,0,9,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393747
  decide +kernel

theorem step427971 : Forces 13 101 15 [1,7,0,6,10,12,9,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427972 : Forces 13 101 15 [1,7,14,6,10,12,9,4,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step427973 : Forces 13 101 15 [1,7,0,6,10,12,9,4,11,14,3,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step393748 : Forces 13 101 14 [1,7,0,6,10,12,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step427971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327788 : Forces 13 101 13 [1,7,0,6,10,12,9,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393748
  decide +kernel

theorem step327789 : Forces 13 101 13 [1,7,0,6,10,0,9,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232984 : Forces 13 101 12 [1,7,0,6,10,0,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327787⟩, True.intro⟩, True.intro⟩, step327788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232985 : Forces 13 101 12 [1,7,0,6,10,0,9,4,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step152417 : Forces 13 101 11 [1,7,0,6,10,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232982⟩, True.intro⟩, True.intro⟩, step232983⟩, True.intro⟩, True.intro⟩, step232984⟩, step232985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232986 : Forces 13 101 12 [1,7,0,6,0,10,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step232987 : Forces 13 101 12 [1,7,11,6,0,10,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step327790 : Forces 13 101 13 [1,7,0,6,11,10,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327791 : Forces 13 101 13 [1,7,12,6,11,10,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step427974 : Forces 13 101 15 [1,7,0,6,11,10,9,4,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427975 : Forces 13 101 15 [1,7,14,6,11,10,9,4,12,0,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step427976 : Forces 13 101 15 [1,7,0,6,11,10,9,4,12,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step393749 : Forces 13 101 14 [1,7,0,6,11,10,9,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step427974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327792 : Forces 13 101 13 [1,7,0,6,11,10,9,4,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393749
  decide +kernel

theorem step327793 : Forces 13 101 13 [1,7,0,6,11,10,9,4,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232988 : Forces 13 101 12 [1,7,0,6,11,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327792⟩, step327793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327794 : Forces 13 101 13 [1,7,0,6,0,10,9,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327795 : Forces 13 101 13 [1,7,12,6,0,10,9,4,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step427977 : Forces 13 101 15 [1,7,0,6,12,10,9,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427978 : Forces 13 101 15 [1,7,14,6,12,10,9,4,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step427979 : Forces 13 101 15 [1,7,0,6,12,10,9,4,11,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step393750 : Forces 13 101 14 [1,7,0,6,12,10,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step427977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327796 : Forces 13 101 13 [1,7,0,6,12,10,9,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393750
  decide +kernel

theorem step327797 : Forces 13 101 13 [1,7,0,6,0,10,9,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232989 : Forces 13 101 12 [1,7,0,6,0,10,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327795⟩, True.intro⟩, step327796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327798 : Forces 13 101 13 [1,7,0,6,0,10,9,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step327799 : Forces 13 101 13 [1,7,12,6,0,10,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step442866 : Forces 13 101 16 [1,7,0,6,12,10,9,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442867 : Forces 13 101 16 [1,7,15,6,12,10,9,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step442868 : Forces 13 101 16 [1,7,0,6,12,10,9,4,15,11,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step427980 : Forces 13 101 15 [1,7,0,6,12,10,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step442866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393751 : Forces 13 101 14 [1,7,0,6,12,10,9,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427980
  decide +kernel

theorem step327800 : Forces 13 101 13 [1,7,0,6,12,10,9,4,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step393751
  decide +kernel

theorem step327801 : Forces 13 101 13 [1,7,0,6,0,10,9,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step232990 : Forces 13 101 12 [1,7,0,6,0,10,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step327798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327799⟩, True.intro⟩, step327800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152418 : Forces 13 101 11 [1,7,0,6,0,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232987⟩, True.intro⟩, step232988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232989⟩, step232990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232991 : Forces 13 101 12 [1,7,0,6,0,0,9,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step327802 : Forces 13 101 13 [1,7,11,6,0,0,9,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step327803 : Forces 13 101 13 [1,7,11,6,12,0,9,4,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step327804 : Forces 13 101 13 [1,7,11,6,0,12,9,4,10,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step327805 : Forces 13 101 13 [1,7,11,6,0,0,9,4,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232992 : Forces 13 101 12 [1,7,11,6,0,0,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327803⟩, step327804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327806 : Forces 13 101 13 [1,7,0,6,11,0,9,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step442869 : Forces 13 101 16 [1,7,12,6,11,0,9,4,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step442870 : Forces 13 101 16 [1,7,12,6,11,15,9,4,10,0,3,2] [] Required := by
  refine collision 0 4 4 6 26 ?_
  decide +kernel

theorem step442871 : Forces 13 101 16 [1,7,12,6,11,0,9,4,10,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step427981 : Forces 13 101 15 [1,7,12,6,11,0,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step442869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393752 : Forces 13 101 14 [1,7,12,6,11,0,9,4,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step427981
  decide +kernel

theorem step327807 : Forces 13 101 13 [1,7,12,6,11,0,9,4,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393752
  decide +kernel

theorem step327808 : Forces 13 101 13 [1,7,0,6,11,12,9,4,10,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step327809 : Forces 13 101 13 [1,7,0,6,11,0,9,4,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232993 : Forces 13 101 12 [1,7,0,6,11,0,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327807⟩, True.intro⟩, True.intro⟩, step327808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327810 : Forces 13 101 13 [1,7,0,6,0,11,9,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327811 : Forces 13 101 13 [1,7,12,6,0,11,9,4,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step327812 : Forces 13 101 13 [1,7,0,6,12,11,9,4,10,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step327813 : Forces 13 101 13 [1,7,0,6,0,11,9,4,10,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step232994 : Forces 13 101 12 [1,7,0,6,0,11,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327811⟩, True.intro⟩, step327812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232995 : Forces 13 101 12 [1,7,0,6,0,0,9,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152419 : Forces 13 101 11 [1,7,0,6,0,0,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232992⟩, True.intro⟩, step232993⟩, step232994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152420 : Forces 13 101 11 [1,7,0,6,0,0,9,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step89575 : Forces 13 101 10 [1,7,0,6,0,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152416⟩, True.intro⟩, step152417⟩, step152418⟩, True.intro⟩, True.intro⟩, step152419⟩, step152420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152421 : Forces 13 101 11 [1,7,0,6,0,0,0,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step232996 : Forces 13 101 12 [1,7,10,6,0,0,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step232997 : Forces 13 101 12 [1,7,10,6,11,0,0,4,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step327814 : Forces 13 101 13 [1,7,10,6,0,11,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step327815 : Forces 13 101 13 [1,7,10,6,12,11,0,4,9,0,3,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step327816 : Forces 13 101 13 [1,7,10,6,0,11,12,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step327817 : Forces 13 101 13 [1,7,10,6,0,11,0,4,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232998 : Forces 13 101 12 [1,7,10,6,0,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327815⟩, True.intro⟩, step327816⟩, True.intro⟩, True.intro⟩, step327817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232999 : Forces 13 101 12 [1,7,10,6,0,0,11,4,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step233000 : Forces 13 101 12 [1,7,10,6,0,0,0,4,9,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step152422 : Forces 13 101 11 [1,7,10,6,0,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232997⟩, step232998⟩, step232999⟩, True.intro⟩, True.intro⟩, step233000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233001 : Forces 13 101 12 [1,7,0,6,10,0,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step327818 : Forces 13 101 13 [1,7,11,6,10,0,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step427982 : Forces 13 101 15 [1,7,11,6,10,12,0,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427983 : Forces 13 101 15 [1,7,11,6,10,12,14,4,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step427984 : Forces 13 101 15 [1,7,11,6,10,12,0,4,9,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step393753 : Forces 13 101 14 [1,7,11,6,10,12,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427983⟩, True.intro⟩, True.intro⟩, step427984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327819 : Forces 13 101 13 [1,7,11,6,10,12,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393753
  decide +kernel

theorem step327820 : Forces 13 101 13 [1,7,11,6,10,0,12,4,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step327821 : Forces 13 101 13 [1,7,11,6,10,0,0,4,9,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233002 : Forces 13 101 12 [1,7,11,6,10,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327819⟩, step327820⟩, True.intro⟩, True.intro⟩, step327821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327822 : Forces 13 101 13 [1,7,0,6,10,11,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step427985 : Forces 13 101 15 [1,7,12,6,10,11,0,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427986 : Forces 13 101 15 [1,7,12,6,10,11,14,4,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step427987 : Forces 13 101 15 [1,7,12,6,10,11,0,4,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step393754 : Forces 13 101 14 [1,7,12,6,10,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427986⟩, True.intro⟩, True.intro⟩, step427987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327823 : Forces 13 101 13 [1,7,12,6,10,11,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393754
  decide +kernel

theorem step327824 : Forces 13 101 13 [1,7,0,6,10,11,12,4,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step327825 : Forces 13 101 13 [1,7,0,6,10,11,0,4,9,12,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step233003 : Forces 13 101 12 [1,7,0,6,10,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327824⟩, True.intro⟩, True.intro⟩, step327825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327826 : Forces 13 101 13 [1,7,0,6,10,0,11,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step427988 : Forces 13 101 15 [1,7,12,6,10,0,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427989 : Forces 13 101 15 [1,7,12,6,10,14,11,4,9,0,3,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step427990 : Forces 13 101 15 [1,7,12,6,10,0,11,4,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step393755 : Forces 13 101 14 [1,7,12,6,10,0,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327827 : Forces 13 101 13 [1,7,12,6,10,0,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393755
  decide +kernel

theorem step427991 : Forces 13 101 15 [1,7,0,6,10,12,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427992 : Forces 13 101 15 [1,7,14,6,10,12,11,4,9,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step427993 : Forces 13 101 15 [1,7,0,6,10,12,11,4,9,14,3,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step393756 : Forces 13 101 14 [1,7,0,6,10,12,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327828 : Forces 13 101 13 [1,7,0,6,10,12,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393756
  decide +kernel

theorem step327829 : Forces 13 101 13 [1,7,0,6,10,0,11,4,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step233004 : Forces 13 101 12 [1,7,0,6,10,0,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327827⟩, True.intro⟩, True.intro⟩, step327828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233005 : Forces 13 101 12 [1,7,0,6,10,0,0,4,9,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step152423 : Forces 13 101 11 [1,7,0,6,10,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step233001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233002⟩, True.intro⟩, True.intro⟩, step233003⟩, step233004⟩, True.intro⟩, True.intro⟩, step233005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233006 : Forces 13 101 12 [1,7,0,6,0,10,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step327830 : Forces 13 101 13 [1,7,11,6,0,10,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step327831 : Forces 13 101 13 [1,7,11,6,12,10,0,4,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step327832 : Forces 13 101 13 [1,7,11,6,0,10,12,4,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step327833 : Forces 13 101 13 [1,7,11,6,0,10,0,4,9,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233007 : Forces 13 101 12 [1,7,11,6,0,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327831⟩, True.intro⟩, step327832⟩, True.intro⟩, True.intro⟩, step327833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327834 : Forces 13 101 13 [1,7,0,6,11,10,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step427994 : Forces 13 101 15 [1,7,12,6,11,10,0,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427995 : Forces 13 101 15 [1,7,12,6,11,10,14,4,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step427996 : Forces 13 101 15 [1,7,12,6,11,10,0,4,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step393757 : Forces 13 101 14 [1,7,12,6,11,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427995⟩, True.intro⟩, True.intro⟩, step427996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327835 : Forces 13 101 13 [1,7,12,6,11,10,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393757
  decide +kernel

theorem step427997 : Forces 13 101 15 [1,7,0,6,11,10,12,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427998 : Forces 13 101 15 [1,7,14,6,11,10,12,4,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step427999 : Forces 13 101 15 [1,7,0,6,11,10,12,4,9,14,3,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step393758 : Forces 13 101 14 [1,7,0,6,11,10,12,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327836 : Forces 13 101 13 [1,7,0,6,11,10,12,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393758
  decide +kernel

theorem step327837 : Forces 13 101 13 [1,7,0,6,11,10,0,4,9,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233008 : Forces 13 101 12 [1,7,0,6,11,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327836⟩, True.intro⟩, True.intro⟩, step327837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327838 : Forces 13 101 13 [1,7,0,6,0,10,11,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327839 : Forces 13 101 13 [1,7,12,6,0,10,11,4,9,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step428000 : Forces 13 101 15 [1,7,0,6,12,10,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428001 : Forces 13 101 15 [1,7,14,6,12,10,11,4,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step428002 : Forces 13 101 15 [1,7,0,6,12,10,11,4,9,14,3,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step393759 : Forces 13 101 14 [1,7,0,6,12,10,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step428000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327840 : Forces 13 101 13 [1,7,0,6,12,10,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393759
  decide +kernel

theorem step327841 : Forces 13 101 13 [1,7,0,6,0,10,11,4,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step233009 : Forces 13 101 12 [1,7,0,6,0,10,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327839⟩, True.intro⟩, step327840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233010 : Forces 13 101 12 [1,7,0,6,0,10,0,4,9,11,3,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step152424 : Forces 13 101 11 [1,7,0,6,0,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step233006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233007⟩, True.intro⟩, step233008⟩, True.intro⟩, step233009⟩, True.intro⟩, True.intro⟩, step233010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233011 : Forces 13 101 12 [1,7,0,6,0,0,10,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step327842 : Forces 13 101 13 [1,7,11,6,0,0,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step327843 : Forces 13 101 13 [1,7,11,6,12,0,10,4,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step442872 : Forces 13 101 16 [1,7,11,6,0,12,10,4,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step448801 : Forces 13 101 17 [1,7,11,6,15,12,10,4,9,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step448802 : Forces 13 101 17 [1,7,11,6,15,12,10,4,9,16,3,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step442873 : Forces 13 101 16 [1,7,11,6,15,12,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step448801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442874 : Forces 13 101 16 [1,7,11,6,0,12,10,4,9,15,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step428003 : Forces 13 101 15 [1,7,11,6,0,12,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step442872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393760 : Forces 13 101 14 [1,7,11,6,0,12,10,4,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step428003
  decide +kernel

theorem step327844 : Forces 13 101 13 [1,7,11,6,0,12,10,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393760
  decide +kernel

theorem step327845 : Forces 13 101 13 [1,7,11,6,0,0,10,4,9,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233012 : Forces 13 101 12 [1,7,11,6,0,0,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327843⟩, step327844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327846 : Forces 13 101 13 [1,7,0,6,11,0,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step442875 : Forces 13 101 16 [1,7,12,6,11,0,10,4,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step442876 : Forces 13 101 16 [1,7,12,6,11,15,10,4,9,0,3,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step442877 : Forces 13 101 16 [1,7,12,6,11,0,10,4,9,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step428004 : Forces 13 101 15 [1,7,12,6,11,0,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step442875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393761 : Forces 13 101 14 [1,7,12,6,11,0,10,4,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step428004
  decide +kernel

theorem step327847 : Forces 13 101 13 [1,7,12,6,11,0,10,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393761
  decide +kernel

theorem step327848 : Forces 13 101 13 [1,7,0,6,11,12,10,4,9,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step327849 : Forces 13 101 13 [1,7,0,6,11,0,10,4,9,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233013 : Forces 13 101 12 [1,7,0,6,11,0,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327847⟩, True.intro⟩, True.intro⟩, step327848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327850 : Forces 13 101 13 [1,7,0,6,0,11,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327851 : Forces 13 101 13 [1,7,12,6,0,11,10,4,9,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step327852 : Forces 13 101 13 [1,7,0,6,12,11,10,4,9,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step327853 : Forces 13 101 13 [1,7,0,6,0,11,10,4,9,12,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step233014 : Forces 13 101 12 [1,7,0,6,0,11,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327851⟩, True.intro⟩, step327852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233015 : Forces 13 101 12 [1,7,0,6,0,0,10,4,9,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152425 : Forces 13 101 11 [1,7,0,6,0,0,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step233011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233012⟩, True.intro⟩, step233013⟩, step233014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152426 : Forces 13 101 11 [1,7,0,6,0,0,0,4,9,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step89576 : Forces 13 101 10 [1,7,0,6,0,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152422⟩, True.intro⟩, step152423⟩, step152424⟩, step152425⟩, True.intro⟩, True.intro⟩, step152426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152427 : Forces 13 101 11 [1,7,0,6,0,0,0,4,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step152428 : Forces 13 101 11 [1,7,10,6,0,0,0,4,0,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x1525282279a2948)] ?_
  decide +kernel

theorem step233016 : Forces 13 101 12 [1,7,0,6,10,0,0,4,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step233017 : Forces 13 101 12 [1,7,11,6,10,0,0,4,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a089a318a)] ?_
  decide +kernel

theorem step393762 : Forces 13 101 14 [1,7,0,6,10,11,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step393763 : Forces 13 101 14 [1,7,13,6,10,11,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step442878 : Forces 13 101 16 [1,7,0,6,10,11,13,4,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442879 : Forces 13 101 16 [1,7,15,6,10,11,13,4,0,9,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step442880 : Forces 13 101 16 [1,7,0,6,10,11,13,4,15,9,3,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step428005 : Forces 13 101 15 [1,7,0,6,10,11,13,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step442878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393764 : Forces 13 101 14 [1,7,0,6,10,11,13,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step428005
  decide +kernel

theorem step393765 : Forces 13 101 14 [1,7,0,6,10,11,0,4,13,9,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step327854 : Forces 13 101 13 [1,7,0,6,10,11,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393764⟩, True.intro⟩, step393765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233018 : Forces 13 101 12 [1,7,0,6,10,11,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327854
  decide +kernel

theorem step233019 : Forces 13 101 12 [1,7,0,6,10,0,11,4,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step233020 : Forces 13 101 12 [1,7,0,6,10,0,0,4,11,9,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] ?_
  decide +kernel

theorem step152429 : Forces 13 101 11 [1,7,0,6,10,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step233016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233017⟩, True.intro⟩, True.intro⟩, step233018⟩, step233019⟩, True.intro⟩, step233020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233021 : Forces 13 101 12 [1,7,0,6,0,10,0,4,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step393766 : Forces 13 101 14 [1,7,11,6,0,10,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step393767 : Forces 13 101 14 [1,7,11,6,13,10,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step393768 : Forces 13 101 14 [1,7,11,6,0,10,13,4,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step393769 : Forces 13 101 14 [1,7,11,6,0,10,0,4,13,9,3,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step327855 : Forces 13 101 13 [1,7,11,6,0,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393767⟩, True.intro⟩, step393768⟩, True.intro⟩, step393769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233022 : Forces 13 101 12 [1,7,11,6,0,10,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327855
  decide +kernel

theorem step393770 : Forces 13 101 14 [1,7,0,6,11,10,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step393771 : Forces 13 101 14 [1,7,13,6,11,10,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step393772 : Forces 13 101 14 [1,7,0,6,11,10,13,4,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step393773 : Forces 13 101 14 [1,7,0,6,11,10,0,4,13,9,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step327856 : Forces 13 101 13 [1,7,0,6,11,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393772⟩, True.intro⟩, step393773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233023 : Forces 13 101 12 [1,7,0,6,11,10,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327856
  decide +kernel

theorem step393774 : Forces 13 101 14 [1,7,0,6,0,10,11,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step393775 : Forces 13 101 14 [1,7,13,6,0,10,11,4,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step448803 : Forces 13 101 17 [1,7,0,6,13,10,11,4,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448804 : Forces 13 101 17 [1,7,16,6,13,10,11,4,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 23 ?_
  decide +kernel

theorem step448805 : Forces 13 101 17 [1,7,0,6,13,10,11,4,16,9,3,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step442881 : Forces 13 101 16 [1,7,0,6,13,10,11,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step448803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428006 : Forces 13 101 15 [1,7,0,6,13,10,11,4,0,9,3,2] [] Required := by
  refine advance 6 8 ?_ step442881
  decide +kernel

theorem step393776 : Forces 13 101 14 [1,7,0,6,13,10,11,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step428006
  decide +kernel

theorem step393777 : Forces 13 101 14 [1,7,0,6,0,10,11,4,13,9,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step327857 : Forces 13 101 13 [1,7,0,6,0,10,11,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393775⟩, True.intro⟩, step393776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233024 : Forces 13 101 12 [1,7,0,6,0,10,11,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327857
  decide +kernel

theorem step233025 : Forces 13 101 12 [1,7,0,6,0,10,0,4,11,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step152430 : Forces 13 101 11 [1,7,0,6,0,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step233021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233022⟩, True.intro⟩, step233023⟩, True.intro⟩, step233024⟩, True.intro⟩, step233025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152431 : Forces 13 101 11 [1,7,0,6,0,0,10,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step152432 : Forces 13 101 11 [1,7,0,6,0,0,0,4,10,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step89577 : Forces 13 101 10 [1,7,0,6,0,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step152427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152428⟩, True.intro⟩, step152429⟩, step152430⟩, step152431⟩, True.intro⟩, step152432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
