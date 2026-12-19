import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43103 : Forces 13 101 9 [1,0,0,6,0,7,0,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step152462 : Forces 13 101 11 [1,8,0,6,0,7,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step233060 : Forces 13 101 12 [1,8,10,6,0,7,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step233061 : Forces 13 101 12 [1,8,10,6,11,7,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step233062 : Forces 13 101 12 [1,8,10,6,0,7,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step327899 : Forces 13 101 13 [1,8,10,6,0,7,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step327900 : Forces 13 101 13 [1,8,10,6,12,7,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step327901 : Forces 13 101 13 [1,8,10,6,0,7,12,4,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step327902 : Forces 13 101 13 [1,8,10,6,0,7,0,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233063 : Forces 13 101 12 [1,8,10,6,0,7,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327900⟩, True.intro⟩, step327901⟩, True.intro⟩, True.intro⟩, step327902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233064 : Forces 13 101 12 [1,8,10,6,0,7,0,4,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step152463 : Forces 13 101 11 [1,8,10,6,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233061⟩, True.intro⟩, step233062⟩, True.intro⟩, step233063⟩, step233064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233065 : Forces 13 101 12 [1,8,0,6,10,7,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step233066 : Forces 13 101 12 [1,8,11,6,10,7,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step327903 : Forces 13 101 13 [1,8,0,6,10,7,11,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step327904 : Forces 13 101 13 [1,8,12,6,10,7,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step327905 : Forces 13 101 13 [1,8,0,6,10,7,11,4,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step327906 : Forces 13 101 13 [1,8,0,6,10,7,11,4,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233067 : Forces 13 101 12 [1,8,0,6,10,7,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327905⟩, step327906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327907 : Forces 13 101 13 [1,8,0,6,10,7,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327908 : Forces 13 101 13 [1,8,12,6,10,7,0,4,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step327909 : Forces 13 101 13 [1,8,0,6,10,7,12,4,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step327910 : Forces 13 101 13 [1,8,0,6,10,7,0,4,11,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233068 : Forces 13 101 12 [1,8,0,6,10,7,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327909⟩, True.intro⟩, True.intro⟩, step327910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233069 : Forces 13 101 12 [1,8,0,6,10,7,0,4,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step152464 : Forces 13 101 11 [1,8,0,6,10,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233067⟩, True.intro⟩, step233068⟩, step233069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233070 : Forces 13 101 12 [1,8,0,6,0,7,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step233071 : Forces 13 101 12 [1,8,11,6,0,7,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step233072 : Forces 13 101 12 [1,8,0,6,11,7,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step327911 : Forces 13 101 13 [1,8,0,6,0,7,10,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327912 : Forces 13 101 13 [1,8,12,6,0,7,10,4,11,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step327913 : Forces 13 101 13 [1,8,0,6,12,7,10,4,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step327914 : Forces 13 101 13 [1,8,0,6,0,7,10,4,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step233073 : Forces 13 101 12 [1,8,0,6,0,7,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327912⟩, True.intro⟩, step327913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233074 : Forces 13 101 12 [1,8,0,6,0,7,10,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152465 : Forces 13 101 11 [1,8,0,6,0,7,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233071⟩, True.intro⟩, step233072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233073⟩, step233074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233075 : Forces 13 101 12 [1,8,0,6,0,7,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step327915 : Forces 13 101 13 [1,8,11,6,0,7,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step327916 : Forces 13 101 13 [1,8,11,6,12,7,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step327917 : Forces 13 101 13 [1,8,11,6,0,7,12,4,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step327918 : Forces 13 101 13 [1,8,11,6,0,7,0,4,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233076 : Forces 13 101 12 [1,8,11,6,0,7,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327916⟩, True.intro⟩, step327917⟩, True.intro⟩, True.intro⟩, step327918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327919 : Forces 13 101 13 [1,8,0,6,11,7,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step327920 : Forces 13 101 13 [1,8,12,6,11,7,0,4,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step327921 : Forces 13 101 13 [1,8,0,6,11,7,12,4,10,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step327922 : Forces 13 101 13 [1,8,0,6,11,7,0,4,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233077 : Forces 13 101 12 [1,8,0,6,11,7,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327921⟩, True.intro⟩, True.intro⟩, step327922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327923 : Forces 13 101 13 [1,8,0,6,0,7,11,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step327924 : Forces 13 101 13 [1,8,12,6,0,7,11,4,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step327925 : Forces 13 101 13 [1,8,0,6,12,7,11,4,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step327926 : Forces 13 101 13 [1,8,0,6,0,7,11,4,10,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step233078 : Forces 13 101 12 [1,8,0,6,0,7,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327924⟩, True.intro⟩, step327925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233079 : Forces 13 101 12 [1,8,0,6,0,7,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152466 : Forces 13 101 11 [1,8,0,6,0,7,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233076⟩, True.intro⟩, step233077⟩, True.intro⟩, step233078⟩, True.intro⟩, True.intro⟩, step233079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233080 : Forces 13 101 12 [1,8,0,6,0,7,0,4,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step327927 : Forces 13 101 13 [1,8,11,6,0,7,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step327928 : Forces 13 101 13 [1,8,11,6,12,7,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step327929 : Forces 13 101 13 [1,8,11,6,0,7,12,4,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step327930 : Forces 13 101 13 [1,8,11,6,0,7,0,4,12,10,3,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step233081 : Forces 13 101 12 [1,8,11,6,0,7,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step327927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327928⟩, True.intro⟩, step327929⟩, True.intro⟩, step327930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327931 : Forces 13 101 13 [1,8,0,6,11,7,0,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step327932 : Forces 13 101 13 [1,8,12,6,11,7,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step428012 : Forces 13 101 15 [1,8,0,6,11,7,12,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428013 : Forces 13 101 15 [1,8,14,6,11,7,12,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step428014 : Forces 13 101 15 [1,8,0,6,11,7,12,4,14,10,3,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step393780 : Forces 13 101 14 [1,8,0,6,11,7,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step428012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327933 : Forces 13 101 13 [1,8,0,6,11,7,12,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393780
  decide +kernel

theorem step327934 : Forces 13 101 13 [1,8,0,6,11,7,0,4,12,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step233082 : Forces 13 101 12 [1,8,0,6,11,7,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step327931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327933⟩, True.intro⟩, step327934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233083 : Forces 13 101 12 [1,8,0,6,0,7,11,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step233084 : Forces 13 101 12 [1,8,0,6,0,7,0,4,11,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step152467 : Forces 13 101 11 [1,8,0,6,0,7,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step233080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233081⟩, True.intro⟩, step233082⟩, True.intro⟩, step233083⟩, True.intro⟩, step233084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89604 : Forces 13 101 10 [1,8,0,6,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152463⟩, True.intro⟩, step152464⟩, True.intro⟩, step152465⟩, True.intro⟩, step152466⟩, step152467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43104 : Forces 13 101 9 [1,8,0,6,0,7,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89604
  decide +kernel

theorem step89605 : Forces 13 101 10 [1,0,8,6,0,7,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step233085 : Forces 13 101 12 [1,9,8,6,0,7,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step233086 : Forces 13 101 12 [1,9,8,6,11,7,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step233087 : Forces 13 101 12 [1,9,8,6,0,7,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step327935 : Forces 13 101 13 [1,9,8,6,0,7,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step327936 : Forces 13 101 13 [1,9,8,6,12,7,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step327937 : Forces 13 101 13 [1,9,8,6,0,7,12,4,11,0,3,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step327938 : Forces 13 101 13 [1,9,8,6,0,7,0,4,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233088 : Forces 13 101 12 [1,9,8,6,0,7,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327936⟩, True.intro⟩, step327937⟩, True.intro⟩, True.intro⟩, step327938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233089 : Forces 13 101 12 [1,9,8,6,0,7,0,4,0,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step152468 : Forces 13 101 11 [1,9,8,6,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233086⟩, True.intro⟩, step233087⟩, True.intro⟩, step233088⟩, step233089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89606 : Forces 13 101 10 [1,9,8,6,0,7,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152468
  decide +kernel

theorem step89607 : Forces 13 101 10 [1,0,8,6,9,7,0,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step152469 : Forces 13 101 11 [1,0,8,6,0,7,9,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step152470 : Forces 13 101 11 [1,10,8,6,0,7,9,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step152471 : Forces 13 101 11 [1,0,8,6,10,7,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step152472 : Forces 13 101 11 [1,0,8,6,0,7,9,4,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step152473 : Forces 13 101 11 [1,0,8,6,0,7,9,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step89608 : Forces 13 101 10 [1,0,8,6,0,7,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152470⟩, True.intro⟩, True.intro⟩, step152471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152472⟩, step152473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152474 : Forces 13 101 11 [1,0,8,6,0,7,0,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step327939 : Forces 13 101 13 [1,10,8,6,0,7,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step327940 : Forces 13 101 13 [1,10,8,6,12,7,0,4,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step327941 : Forces 13 101 13 [1,10,8,6,0,7,12,4,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step327942 : Forces 13 101 13 [1,10,8,6,0,7,0,4,9,12,3,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step233090 : Forces 13 101 12 [1,10,8,6,0,7,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327940⟩, True.intro⟩, step327941⟩, True.intro⟩, True.intro⟩, step327942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152475 : Forces 13 101 11 [1,10,8,6,0,7,0,4,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step233090
  decide +kernel

theorem step152476 : Forces 13 101 11 [1,0,8,6,10,7,0,4,9,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c52462904c939841ca1ce4162882),(834,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step152477 : Forces 13 101 11 [1,0,8,6,0,7,10,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step152478 : Forces 13 101 11 [1,0,8,6,0,7,0,4,9,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step89609 : Forces 13 101 10 [1,0,8,6,0,7,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152475⟩, True.intro⟩, True.intro⟩, step152476⟩, True.intro⟩, step152477⟩, True.intro⟩, True.intro⟩, step152478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89610 : Forces 13 101 10 [1,0,8,6,0,7,0,4,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step43105 : Forces 13 101 9 [1,0,8,6,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89606⟩, True.intro⟩, True.intro⟩, step89607⟩, True.intro⟩, step89608⟩, True.intro⟩, step89609⟩, step89610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43106 : Forces 13 101 9 [1,0,0,6,8,7,0,4,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882),(1,p 0x294a0a1082)] ?_
  decide +kernel

theorem step89611 : Forces 13 101 10 [1,0,0,6,0,7,8,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step233091 : Forces 13 101 12 [1,9,0,6,0,7,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step393781 : Forces 13 101 14 [1,9,11,6,0,7,8,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step393782 : Forces 13 101 14 [1,9,11,6,13,7,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step393783 : Forces 13 101 14 [1,9,11,6,0,7,8,4,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step393784 : Forces 13 101 14 [1,9,11,6,0,7,8,4,0,13,3,2] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step327943 : Forces 13 101 13 [1,9,11,6,0,7,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393783⟩, step393784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233092 : Forces 13 101 12 [1,9,11,6,0,7,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327943
  decide +kernel

theorem step393785 : Forces 13 101 14 [1,9,0,6,11,7,8,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step393786 : Forces 13 101 14 [1,9,13,6,11,7,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step393787 : Forces 13 101 14 [1,9,0,6,11,7,8,4,13,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step393788 : Forces 13 101 14 [1,9,0,6,11,7,8,4,0,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step327944 : Forces 13 101 13 [1,9,0,6,11,7,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393787⟩, step393788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233093 : Forces 13 101 12 [1,9,0,6,11,7,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327944
  decide +kernel

theorem step233094 : Forces 13 101 12 [1,9,0,6,0,7,8,4,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step393789 : Forces 13 101 14 [1,9,0,6,0,7,8,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step393790 : Forces 13 101 14 [1,9,13,6,0,7,8,4,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step393791 : Forces 13 101 14 [1,9,0,6,13,7,8,4,0,11,3,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step393792 : Forces 13 101 14 [1,9,0,6,0,7,8,4,13,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step327945 : Forces 13 101 13 [1,9,0,6,0,7,8,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step393789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393790⟩, True.intro⟩, step393791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233095 : Forces 13 101 12 [1,9,0,6,0,7,8,4,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step327945
  decide +kernel

theorem step152479 : Forces 13 101 11 [1,9,0,6,0,7,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233092⟩, True.intro⟩, step233093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233094⟩, step233095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89612 : Forces 13 101 10 [1,9,0,6,0,7,8,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152479
  decide +kernel

theorem step89613 : Forces 13 101 10 [1,0,9,6,0,7,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step89614 : Forces 13 101 10 [1,0,0,6,9,7,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step89615 : Forces 13 101 10 [1,0,0,6,0,7,8,4,9,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89616 : Forces 13 101 10 [1,0,0,6,0,7,8,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step43107 : Forces 13 101 9 [1,0,0,6,0,7,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89612⟩, step89613⟩, True.intro⟩, step89614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89615⟩, step89616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89617 : Forces 13 101 10 [1,0,0,6,0,7,0,4,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step233096 : Forces 13 101 12 [1,9,0,6,0,7,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step393793 : Forces 13 101 14 [1,9,11,6,0,7,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step393794 : Forces 13 101 14 [1,9,11,6,13,7,0,4,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step393795 : Forces 13 101 14 [1,9,11,6,0,7,13,4,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step393796 : Forces 13 101 14 [1,9,11,6,0,7,0,4,8,13,3,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step327946 : Forces 13 101 13 [1,9,11,6,0,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393794⟩, True.intro⟩, step393795⟩, True.intro⟩, True.intro⟩, step393796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233097 : Forces 13 101 12 [1,9,11,6,0,7,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327946
  decide +kernel

theorem step233098 : Forces 13 101 12 [1,9,0,6,11,7,0,4,8,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step393797 : Forces 13 101 14 [1,9,0,6,0,7,11,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step393798 : Forces 13 101 14 [1,9,13,6,0,7,11,4,8,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step393799 : Forces 13 101 14 [1,9,0,6,13,7,11,4,8,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e3c518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step393800 : Forces 13 101 14 [1,9,0,6,0,7,11,4,8,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step327947 : Forces 13 101 13 [1,9,0,6,0,7,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393798⟩, True.intro⟩, step393799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233099 : Forces 13 101 12 [1,9,0,6,0,7,11,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327947
  decide +kernel

theorem step233100 : Forces 13 101 12 [1,9,0,6,0,7,0,4,8,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step152480 : Forces 13 101 11 [1,9,0,6,0,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step233096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233097⟩, True.intro⟩, step233098⟩, True.intro⟩, step233099⟩, True.intro⟩, True.intro⟩, step233100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89618 : Forces 13 101 10 [1,9,0,6,0,7,0,4,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152480
  decide +kernel

theorem step152481 : Forces 13 101 11 [1,0,9,6,0,7,0,4,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step393801 : Forces 13 101 14 [1,10,9,6,0,7,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step393802 : Forces 13 101 14 [1,10,9,6,13,7,0,4,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step393803 : Forces 13 101 14 [1,10,9,6,0,7,13,4,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step393804 : Forces 13 101 14 [1,10,9,6,0,7,0,4,8,13,3,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step327948 : Forces 13 101 13 [1,10,9,6,0,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393802⟩, True.intro⟩, step393803⟩, True.intro⟩, True.intro⟩, step393804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233101 : Forces 13 101 12 [1,10,9,6,0,7,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327948
  decide +kernel

theorem step152482 : Forces 13 101 11 [1,10,9,6,0,7,0,4,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step233101
  decide +kernel

theorem step152483 : Forces 13 101 11 [1,0,9,6,10,7,0,4,8,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step152484 : Forces 13 101 11 [1,0,9,6,0,7,10,4,8,0,3,2] [] Required := by
  refine priced 10002 [(417,p 0xc98a48c520628e314626494820a31a3082),(416,p 0x32629231481e314814a3122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step152485 : Forces 13 101 11 [1,0,9,6,0,7,0,4,8,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step89619 : Forces 13 101 10 [1,0,9,6,0,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step152481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152482⟩, True.intro⟩, True.intro⟩, step152483⟩, True.intro⟩, step152484⟩, True.intro⟩, True.intro⟩, step152485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89620 : Forces 13 101 10 [1,0,0,6,9,7,0,4,8,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step89621 : Forces 13 101 10 [1,0,0,6,0,7,9,4,8,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89622 : Forces 13 101 10 [1,0,0,6,0,7,0,4,8,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43108 : Forces 13 101 9 [1,0,0,6,0,7,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step89617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89618⟩, step89619⟩, True.intro⟩, step89620⟩, True.intro⟩, step89621⟩, True.intro⟩, True.intro⟩, step89622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89623 : Forces 13 101 10 [1,0,0,6,0,7,0,4,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step327949 : Forces 13 101 13 [1,9,0,6,0,7,0,4,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step428015 : Forces 13 101 15 [1,9,12,6,0,7,0,4,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step428016 : Forces 13 101 15 [1,9,12,6,14,7,0,4,0,8,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step428017 : Forces 13 101 15 [1,9,12,6,0,7,14,4,0,8,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step428018 : Forces 13 101 15 [1,9,12,6,0,7,0,4,14,8,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step393805 : Forces 13 101 14 [1,9,12,6,0,7,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step428015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428016⟩, True.intro⟩, step428017⟩, True.intro⟩, step428018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327950 : Forces 13 101 13 [1,9,12,6,0,7,0,4,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step393805
  decide +kernel

theorem step428019 : Forces 13 101 15 [1,9,0,6,12,7,0,4,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step442883 : Forces 13 101 16 [1,9,14,6,12,7,0,4,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442884 : Forces 13 101 16 [1,9,14,6,12,7,15,4,0,8,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step442885 : Forces 13 101 16 [1,9,14,6,12,7,0,4,15,8,3,2] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step428020 : Forces 13 101 15 [1,9,14,6,12,7,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step442883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442884⟩, True.intro⟩, step442885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428021 : Forces 13 101 15 [1,9,0,6,12,7,14,4,0,8,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step428022 : Forces 13 101 15 [1,9,0,6,12,7,0,4,14,8,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step393806 : Forces 13 101 14 [1,9,0,6,12,7,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step428019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428021⟩, True.intro⟩, step428022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327951 : Forces 13 101 13 [1,9,0,6,12,7,0,4,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step393806
  decide +kernel

theorem step428023 : Forces 13 101 15 [1,9,0,6,0,7,12,4,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step428024 : Forces 13 101 15 [1,9,14,6,0,7,12,4,0,8,3,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step442886 : Forces 13 101 16 [1,9,0,6,14,7,12,4,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442887 : Forces 13 101 16 [1,9,15,6,14,7,12,4,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step442888 : Forces 13 101 16 [1,9,0,6,14,7,12,4,15,8,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step428025 : Forces 13 101 15 [1,9,0,6,14,7,12,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step442886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428026 : Forces 13 101 15 [1,9,0,6,0,7,12,4,14,8,3,2] [] Required := by
  refine priced 6 [(1,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step393807 : Forces 13 101 14 [1,9,0,6,0,7,12,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step428023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428024⟩, True.intro⟩, step428025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327952 : Forces 13 101 13 [1,9,0,6,0,7,12,4,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step393807
  decide +kernel

theorem step327953 : Forces 13 101 13 [1,9,0,6,0,7,0,4,12,8,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61a31482c418820c2),(2857,p 0x739c294a)] ?_
  decide +kernel

theorem step233102 : Forces 13 101 12 [1,9,0,6,0,7,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step327949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327950⟩, True.intro⟩, step327951⟩, True.intro⟩, step327952⟩, True.intro⟩, step327953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152486 : Forces 13 101 11 [1,9,0,6,0,7,0,4,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step233102
  decide +kernel

theorem step89624 : Forces 13 101 10 [1,9,0,6,0,7,0,4,0,8,3,2] [] Required := by
  refine advance 0 2 ?_ step152486
  decide +kernel

theorem step152487 : Forces 13 101 11 [1,0,9,6,0,7,0,4,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step152488 : Forces 13 101 11 [1,10,9,6,0,7,0,4,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step152489 : Forces 13 101 11 [1,0,9,6,10,7,0,4,0,8,3,2] [] Required := by
  refine priced 20 [(2,p 0x3262504c839841ca1ce4162882),(1,p 0x992941120e60e1882)] ?_
  decide +kernel

theorem step327954 : Forces 13 101 13 [1,0,9,6,0,7,10,4,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step327955 : Forces 13 101 13 [1,12,9,6,0,7,10,4,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step327956 : Forces 13 101 13 [1,0,9,6,12,7,10,4,0,8,3,2] [] Required := by
  refine priced 16 [(1,p 0x3262503127162882),(4,p 0x25290a1082)] ?_
  decide +kernel

theorem step327957 : Forces 13 101 13 [1,0,9,6,0,7,10,4,12,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step233103 : Forces 13 101 12 [1,0,9,6,0,7,10,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step327954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step327955⟩, True.intro⟩, True.intro⟩, step327956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152490 : Forces 13 101 11 [1,0,9,6,0,7,10,4,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step233103
  decide +kernel

theorem step152491 : Forces 13 101 11 [1,0,9,6,0,7,0,4,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step89625 : Forces 13 101 10 [1,0,9,6,0,7,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step152487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152488⟩, True.intro⟩, True.intro⟩, step152489⟩, True.intro⟩, step152490⟩, True.intro⟩, step152491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152492 : Forces 13 101 11 [1,0,0,6,9,7,0,4,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e61072873905962882),(1,p 0x6494a099073073944922082),(1,p 0x264a5044739838e1882)] ?_
  decide +kernel

theorem step152493 : Forces 13 101 11 [1,10,0,6,9,7,0,4,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step152494 : Forces 13 101 11 [1,0,10,6,9,7,0,4,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step152495 : Forces 13 101 11 [1,0,0,6,9,7,10,4,0,8,3,2] [] Required := by
  refine priced 10000 [(909,p 0x1931281493894986922082),(2273,p 0x38a1082),(454,p 0x18c6)] ?_
  decide +kernel

theorem step152496 : Forces 13 101 11 [1,0,0,6,9,7,0,4,10,8,3,2] [] Required := by
  refine collision 3 6 7 10 22 ?_
  decide +kernel

theorem step89626 : Forces 13 101 10 [1,0,0,6,9,7,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step152492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152493⟩, step152494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152495⟩, True.intro⟩, step152496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89627 : Forces 13 101 10 [1,0,0,6,0,7,9,4,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step89628 : Forces 13 101 10 [1,0,0,6,0,7,0,4,9,8,3,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step43109 : Forces 13 101 9 [1,0,0,6,0,7,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step89623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89624⟩, step89625⟩, True.intro⟩, step89626⟩, True.intro⟩, step89627⟩, True.intro⟩, step89628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19314 : Forces 13 101 8 [1,0,0,6,0,7,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43104⟩, step43105⟩, True.intro⟩, step43106⟩, True.intro⟩, step43107⟩, True.intro⟩, step43108⟩, step43109⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
