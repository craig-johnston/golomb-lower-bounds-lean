import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18028 : Forces 13 101 8 [1,4,0,0,0,0,0,6,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c52462904d344f2c518828c2),(1,p 0xcb262924d13cd24418820c2),(1,p 0x32629444f34b1c318818c2)] ?_
  decide +kernel

theorem step18029 : Forces 13 101 8 [1,4,7,0,0,0,0,6,3,0,0,2] [] Required := by
  refine priced 10001 [(667,p 0xcb2629231482a9a268c41852082902),(333,p 0xcb2629231482a9a268a41842082102),(1000,p 0x316b1e6962108)] ?_
  decide +kernel

theorem step40062 : Forces 13 101 9 [1,4,0,7,0,0,0,6,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step40063 : Forces 13 101 9 [1,4,8,7,0,0,0,6,3,0,0,2] [] Required := by
  refine priced 9998 [(256,p 0x659314918a41555320a40c51862883142),(641,p 0x659314918a4134cd18a40a51852882942),(1411,p 0x64a52889a294a)] ?_
  decide +kernel

theorem step40064 : Forces 13 101 9 [1,4,0,7,8,0,0,6,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step40065 : Forces 13 101 9 [1,4,0,7,0,8,0,6,3,0,0,2] [] Required := by
  refine priced 10000 [(571,p 0x659314918a41524e622394834518828c2),(286,p 0x659314918a41524e62231482c518828c2),(286,p 0x659294914a41324e61a314824418820c2),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step40066 : Forces 13 101 9 [1,4,0,7,0,0,8,6,3,0,0,2] [] Required := by
  refine priced 9997 [(816,p 0x659314918a40a51c9a239482c518828c2),(204,p 0x32c98a48a52099e31482c418820c2),(204,p 0x1954a52489a294824418820c2),(409,p 0xc5ac318c)] ?_
  decide +kernel

theorem step40067 : Forces 13 101 9 [1,4,0,7,0,0,0,6,3,8,0,2] [] Required := by
  refine priced 10002 [(91,p 0x64c5a862d2316832aa641482c518828c2),(545,p 0x64c5a862d23168269a239482c518828c2),(91,p 0x64c5a862d23168269a239482c418820c2),(182,p 0x64c5a862d231682689e31482c418820c2),(182,p 0x64c5a862d231682689a31482c418820c2),(182,p 0x3262d431692689a314824418820c2)] ?_
  decide +kernel

theorem step40068 : Forces 13 101 9 [1,4,0,7,0,0,0,6,3,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a9a231482c518828c2),(1,p 0xf34529418c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step18030 : Forces 13 101 8 [1,4,0,7,0,0,0,6,3,0,0,2] [] Required := by
  refine splitGap ?_ step40062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40063⟩, True.intro⟩, step40064⟩, step40065⟩, step40066⟩, True.intro⟩, True.intro⟩, step40067⟩, step40068⟩, True.intro⟩
  decide +kernel

theorem step18031 : Forces 13 101 8 [1,4,0,0,7,0,0,6,3,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2629231482a992628d34618830c2),(667,p 0xcb2629231482a992628d2c518828c2)] ?_
  decide +kernel

theorem step40069 : Forces 13 101 9 [1,4,0,0,0,7,0,6,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step40070 : Forces 13 101 9 [1,4,8,0,0,7,0,6,3,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x659314918a41524e62668c41852082902),(1,p 0x659314914a41324e61e68a41842082102),(3,p 0x3252941ce7162108)] ?_
  decide +kernel

theorem step40071 : Forces 13 101 9 [1,4,0,8,0,7,0,6,3,0,0,2] [] Required := by
  refine priced 10003 [(619,p 0x659314918a41524e626394834518828c2),(103,p 0x659314918a41324e61e314834518828c2),(412,p 0x659314914a41324e61a314824418820c2),(309,p 0xc5ac18c6),(1134,p 0x5ad6)] ?_
  decide +kernel

theorem step40072 : Forces 13 101 9 [1,4,0,0,8,7,0,6,3,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x659314918a41524e612728f34618830c2),(694,p 0x659314918a41524e612728d2c518828c2),(139,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step40073 : Forces 13 101 9 [1,4,0,0,0,7,8,6,3,0,0,2] [] Required := by
  refine priced 10002 [(417,p 0x659314918a40c51c5a8c4d334618830c2),(416,p 0x1964c52452903cd24418820c2),(625,p 0xcaa529234924318818c2)] ?_
  decide +kernel

theorem step40074 : Forces 13 101 9 [1,4,0,0,0,7,0,6,3,8,0,2] [] Required := by
  refine priced 10001 [(104,p 0x64c5a862d231682a51cc4cd34518828c2),(313,p 0x64c5a862d231682a49cc44d34518828c2),(104,p 0x64c5a862d231682a49cc44d2c418820c2),(729,p 0x64c5a862d231682649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step222559 : Forces 13 101 12 [1,4,0,0,0,7,0,6,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step315933 : Forces 13 101 13 [1,4,11,0,0,7,0,6,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step385716 : Forces 13 101 14 [1,4,11,12,0,7,0,6,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step423021 : Forces 13 101 15 [1,4,11,12,13,7,0,6,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423022 : Forces 13 101 15 [1,4,11,12,13,7,14,6,3,0,8,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step423023 : Forces 13 101 15 [1,4,11,12,13,7,0,6,3,14,8,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step385717 : Forces 13 101 14 [1,4,11,12,13,7,0,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step423021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423022⟩, True.intro⟩, True.intro⟩, step423023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423024 : Forces 13 101 15 [1,4,11,12,0,7,13,6,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step423025 : Forces 13 101 15 [1,4,11,12,14,7,13,6,3,0,8,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step423026 : Forces 13 101 15 [1,4,11,12,0,7,13,6,3,14,8,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step385718 : Forces 13 101 14 [1,4,11,12,0,7,13,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step423024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385719 : Forces 13 101 14 [1,4,11,12,0,7,0,6,3,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step315934 : Forces 13 101 13 [1,4,11,12,0,7,0,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step385716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385717⟩, True.intro⟩, step385718⟩, True.intro⟩, True.intro⟩, step385719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385720 : Forces 13 101 14 [1,4,11,0,12,7,0,6,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step423027 : Forces 13 101 15 [1,4,11,13,12,7,0,6,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step450144 : Forces 13 101 18 [1,4,11,13,12,7,14,6,3,0,8,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450145 : Forces 13 101 18 [1,4,11,13,12,7,14,6,3,17,8,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step447905 : Forces 13 101 17 [1,4,11,13,12,7,14,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step450144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440595 : Forces 13 101 16 [1,4,11,13,12,7,14,6,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step447905
  decide +kernel

theorem step423028 : Forces 13 101 15 [1,4,11,13,12,7,14,6,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step440595
  decide +kernel

theorem step423029 : Forces 13 101 15 [1,4,11,13,12,7,0,6,3,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step385721 : Forces 13 101 14 [1,4,11,13,12,7,0,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step423027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423028⟩, True.intro⟩, True.intro⟩, step423029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385722 : Forces 13 101 14 [1,4,11,0,12,7,13,6,3,0,8,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step385723 : Forces 13 101 14 [1,4,11,0,12,7,0,6,3,13,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step315935 : Forces 13 101 13 [1,4,11,0,12,7,0,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step385720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385721⟩, True.intro⟩, True.intro⟩, step385722⟩, True.intro⟩, True.intro⟩, step385723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385724 : Forces 13 101 14 [1,4,11,0,0,7,12,6,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step385725 : Forces 13 101 14 [1,4,11,13,0,7,12,6,3,0,8,2] [] Required := by
  refine collision 1 4 5 9 28 ?_
  decide +kernel

theorem step423030 : Forces 13 101 15 [1,4,11,0,13,7,12,6,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423031 : Forces 13 101 15 [1,4,11,14,13,7,12,6,3,0,8,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step423032 : Forces 13 101 15 [1,4,11,0,13,7,12,6,3,14,8,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step385726 : Forces 13 101 14 [1,4,11,0,13,7,12,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step423030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385727 : Forces 13 101 14 [1,4,11,0,0,7,12,6,3,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step315936 : Forces 13 101 13 [1,4,11,0,0,7,12,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step385724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385725⟩, step385726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315937 : Forces 13 101 13 [1,4,11,0,0,7,0,6,3,12,8,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step222560 : Forces 13 101 12 [1,4,11,0,0,7,0,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step315933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315934⟩, step315935⟩, True.intro⟩, step315936⟩, True.intro⟩, True.intro⟩, step315937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315938 : Forces 13 101 13 [1,4,0,11,0,7,0,6,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step385728 : Forces 13 101 14 [1,4,12,11,0,7,0,6,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step423033 : Forces 13 101 15 [1,4,12,11,13,7,0,6,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423034 : Forces 13 101 15 [1,4,12,11,13,7,14,6,3,0,8,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step423035 : Forces 13 101 15 [1,4,12,11,13,7,0,6,3,14,8,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step385729 : Forces 13 101 14 [1,4,12,11,13,7,0,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step423033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423034⟩, True.intro⟩, True.intro⟩, step423035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423036 : Forces 13 101 15 [1,4,12,11,0,7,13,6,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step440596 : Forces 13 101 16 [1,4,12,11,14,7,13,6,3,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step440597 : Forces 13 101 16 [1,4,12,11,14,7,13,6,3,15,8,2] [] Required := by
  refine collision 3 5 9 12 25 ?_
  decide +kernel

theorem step423037 : Forces 13 101 15 [1,4,12,11,14,7,13,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step440596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423038 : Forces 13 101 15 [1,4,12,11,0,7,13,6,3,14,8,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step385730 : Forces 13 101 14 [1,4,12,11,0,7,13,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step423036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385731 : Forces 13 101 14 [1,4,12,11,0,7,0,6,3,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step315939 : Forces 13 101 13 [1,4,12,11,0,7,0,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step385728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385729⟩, True.intro⟩, step385730⟩, True.intro⟩, True.intro⟩, step385731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385732 : Forces 13 101 14 [1,4,0,11,12,7,0,6,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step423039 : Forces 13 101 15 [1,4,13,11,12,7,0,6,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423040 : Forces 13 101 15 [1,4,13,11,12,7,14,6,3,0,8,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step423041 : Forces 13 101 15 [1,4,13,11,12,7,0,6,3,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step385733 : Forces 13 101 14 [1,4,13,11,12,7,0,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step423039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423040⟩, True.intro⟩, True.intro⟩, step423041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385734 : Forces 13 101 14 [1,4,0,11,12,7,13,6,3,0,8,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step385735 : Forces 13 101 14 [1,4,0,11,12,7,0,6,3,13,8,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step315940 : Forces 13 101 13 [1,4,0,11,12,7,0,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step385732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385734⟩, True.intro⟩, True.intro⟩, step385735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385736 : Forces 13 101 14 [1,4,0,11,0,7,12,6,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385737 : Forces 13 101 14 [1,4,13,11,0,7,12,6,3,0,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step423042 : Forces 13 101 15 [1,4,0,11,13,7,12,6,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423043 : Forces 13 101 15 [1,4,14,11,13,7,12,6,3,0,8,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step423044 : Forces 13 101 15 [1,4,0,11,13,7,12,6,3,14,8,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step385738 : Forces 13 101 14 [1,4,0,11,13,7,12,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step423042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385739 : Forces 13 101 14 [1,4,0,11,0,7,12,6,3,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step315941 : Forces 13 101 13 [1,4,0,11,0,7,12,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step385736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385737⟩, True.intro⟩, step385738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315942 : Forces 13 101 13 [1,4,0,11,0,7,0,6,3,12,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step222561 : Forces 13 101 12 [1,4,0,11,0,7,0,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step315938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315939⟩, True.intro⟩, step315940⟩, True.intro⟩, step315941⟩, True.intro⟩, True.intro⟩, step315942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315943 : Forces 13 101 13 [1,4,0,0,11,7,0,6,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step385740 : Forces 13 101 14 [1,4,12,0,11,7,0,6,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step423045 : Forces 13 101 15 [1,4,12,13,11,7,0,6,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423046 : Forces 13 101 15 [1,4,12,13,11,7,14,6,3,0,8,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step423047 : Forces 13 101 15 [1,4,12,13,11,7,0,6,3,14,8,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step385741 : Forces 13 101 14 [1,4,12,13,11,7,0,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step423045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423046⟩, True.intro⟩, True.intro⟩, step423047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423048 : Forces 13 101 15 [1,4,12,0,11,7,13,6,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423049 : Forces 13 101 15 [1,4,12,14,11,7,13,6,3,0,8,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step423050 : Forces 13 101 15 [1,4,12,0,11,7,13,6,3,14,8,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step385742 : Forces 13 101 14 [1,4,12,0,11,7,13,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step423048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385743 : Forces 13 101 14 [1,4,12,0,11,7,0,6,3,13,8,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step315944 : Forces 13 101 13 [1,4,12,0,11,7,0,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step385740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385741⟩, True.intro⟩, True.intro⟩, step385742⟩, True.intro⟩, True.intro⟩, step385743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385744 : Forces 13 101 14 [1,4,0,12,11,7,0,6,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385745 : Forces 13 101 14 [1,4,13,12,11,7,0,6,3,0,8,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step385746 : Forces 13 101 14 [1,4,0,12,11,7,13,6,3,0,8,2] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40a51c528c34618830c2),(313,p 0x19314918a40a51c528c34518828c2),(313,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step385747 : Forces 13 101 14 [1,4,0,12,11,7,0,6,3,13,8,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step315945 : Forces 13 101 13 [1,4,0,12,11,7,0,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step385744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385746⟩, True.intro⟩, True.intro⟩, step385747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315946 : Forces 13 101 13 [1,4,0,0,11,7,12,6,3,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step315947 : Forces 13 101 13 [1,4,0,0,11,7,0,6,3,12,8,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d2c418820c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step222562 : Forces 13 101 12 [1,4,0,0,11,7,0,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step315943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315944⟩, step315945⟩, True.intro⟩, True.intro⟩, step315946⟩, True.intro⟩, True.intro⟩, step315947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222563 : Forces 13 101 12 [1,4,0,0,0,7,11,6,3,0,8,2] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c520528e4cd2c418820c2),(588,p 0x64c52452903cd24418820c2),(2353,p 0x59218c6)] ?_
  decide +kernel

theorem step222564 : Forces 13 101 12 [1,4,0,0,0,7,0,6,3,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step144366 : Forces 13 101 11 [1,4,0,0,0,7,0,6,3,0,8,2] [] Required := by
  refine splitGap ?_ step222559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222560⟩, step222561⟩, step222562⟩, True.intro⟩, step222563⟩, True.intro⟩, True.intro⟩, step222564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83472 : Forces 13 101 10 [1,4,0,0,0,7,0,6,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144366
  decide +kernel

theorem step40075 : Forces 13 101 9 [1,4,0,0,0,7,0,6,3,0,8,2] [] Required := by
  refine advance 7 9 ?_ step83472
  decide +kernel

theorem step18032 : Forces 13 101 8 [1,4,0,0,0,7,0,6,3,0,0,2] [] Required := by
  refine splitGap ?_ step40069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40070⟩, step40071⟩, step40072⟩, True.intro⟩, step40073⟩, True.intro⟩, True.intro⟩, step40074⟩, step40075⟩, True.intro⟩
  decide +kernel

theorem step18033 : Forces 13 101 8 [1,4,0,0,0,0,7,6,3,0,0,2] [] Required := by
  refine priced 73 [(3,p 0xcb26292314818a3934d12c518828c2),(3,p 0xcb26292314816a39344f2c518828c2),(1,p 0xc94a5112cb24318818c2),(2,p 0xc94a5112c91c318818c2),(1,p 0xc94a50f2c91c318818c2),(2,p 0x18b58d2c91c318818c2),(2,p 0xc5ac2108)] ?_
  decide +kernel

theorem step18034 : Forces 13 101 8 [1,4,0,0,0,0,0,6,3,7,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b50c5a462d055544d34518828c2)] ?_
  decide +kernel

theorem step18035 : Forces 13 101 8 [1,4,0,0,0,0,0,6,3,0,7,2] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step8321 : Forces 13 101 7 [1,4,0,0,0,0,0,6,3,0,0,2] [] Required := by
  refine splitGap ?_ step18028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18029⟩, step18030⟩, step18031⟩, step18032⟩, step18033⟩, True.intro⟩, True.intro⟩, step18034⟩, step18035⟩, True.intro⟩
  decide +kernel

theorem step18036 : Forces 13 101 8 [1,4,0,0,0,0,0,0,3,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a18b4994d344f2c518828c2),(1,p 0x19316a18b4934d13cd24418820c2),(1,p 0xc98b51344f34b1c318818c2)] ?_
  decide +kernel

theorem step18037 : Forces 13 101 8 [1,4,7,0,0,0,0,0,3,6,0,2] [] Required := by
  refine priced 10002 [(357,p 0xc98b50c5a4caaaa678c41862083102),(1072,p 0xc98b50c5a4aa679e58841842082102),(357,p 0xc5ac79a294a)] ?_
  decide +kernel

theorem step18038 : Forces 13 101 8 [1,4,0,7,0,0,0,0,3,6,0,2] [] Required := by
  refine priced 10000 [(583,p 0xc98b50c5a4caa99e394834518828c2),(167,p 0xc98b50c5a4caa99e39482c418820c2),(500,p 0xc98b50c5a4aa679e314824418820c2),(500,p 0xc5ac79a294a)] ?_
  decide +kernel

theorem step40076 : Forces 13 101 9 [1,4,0,0,7,0,0,0,3,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step40077 : Forces 13 101 9 [1,4,8,0,7,0,0,0,3,6,0,2] [] Required := by
  refine priced 10005 [(313,p 0x64c5a862d265554931478c41862083102),(885,p 0x64c5a862d25533c731458a41842082102),(208,p 0x19316a18b4954cf1cc5162106),(469,p 0x316b2279a318a),(313,p 0x1e318c)] ?_
  decide +kernel

theorem step40078 : Forces 13 101 9 [1,4,0,8,7,0,0,0,3,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a862d26554c7314398834518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step144367 : Forces 13 101 11 [1,4,0,0,7,8,0,0,3,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step144368 : Forces 13 101 11 [1,4,10,0,7,8,0,0,3,6,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step144369 : Forces 13 101 11 [1,4,0,10,7,8,0,0,3,6,0,2] [] Required := by
  refine priced 10000 [(500,p 0x3262d4316932a92730739439c834518828c2),(333,p 0x19316a18b4954c739839ca2c418820c2),(667,p 0x19316a18b4954c739839ca24318818c2)] ?_
  decide +kernel

theorem step222565 : Forces 13 101 12 [1,4,0,0,7,8,10,0,3,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step222566 : Forces 13 101 12 [1,4,11,0,7,8,10,0,3,6,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step222567 : Forces 13 101 12 [1,4,0,11,7,8,10,0,3,6,0,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step222568 : Forces 13 101 12 [1,4,0,0,7,8,10,11,3,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step222569 : Forces 13 101 12 [1,4,0,0,7,8,10,0,3,6,11,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step144370 : Forces 13 101 11 [1,4,0,0,7,8,10,0,3,6,0,2] [] Required := by
  refine splitGap ?_ step222565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222566⟩, step222567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222568⟩, True.intro⟩, True.intro⟩, step222569⟩, True.intro⟩
  decide +kernel

theorem step144371 : Forces 13 101 11 [1,4,0,0,7,8,0,10,3,6,0,2] [] Required := by
  refine priced 5000 [(484,p 0x3262d4316918b41524e60e728d2c518828c2),(161,p 0x19316a18b48b5a088e730d24318818c2)] ?_
  decide +kernel

theorem step144372 : Forces 13 101 11 [1,4,0,0,7,8,0,0,3,6,10,2] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step83473 : Forces 13 101 10 [1,4,0,0,7,8,0,0,3,6,0,2] [] Required := by
  refine splitGap ?_ step144367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144368⟩, step144369⟩, True.intro⟩, True.intro⟩, step144370⟩, step144371⟩, True.intro⟩, True.intro⟩, step144372⟩, True.intro⟩
  decide +kernel

theorem step40079 : Forces 13 101 9 [1,4,0,0,7,8,0,0,3,6,0,2] [] Required := by
  refine advance 8 10 ?_ step83473
  decide +kernel

theorem step40080 : Forces 13 101 9 [1,4,0,0,7,0,8,0,3,6,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c88e628d2c418820c2),(278,p 0x64c5a862d254941c78e628d2c418820c2),(556,p 0x64c5a862d254941c78e628d24318818c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step40081 : Forces 13 101 9 [1,4,0,0,7,0,0,8,3,6,0,2] [] Required := by
  refine priced 33 [(1,p 0x64c5a862d231682e990628f2c518828c2),(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0x64c5a862d231682a88e628d2c418820c2),(1,p 0x64c5a862d231682688e628d2c418820c2)] ?_
  decide +kernel

theorem step40082 : Forces 13 101 9 [1,4,0,0,7,0,0,0,3,6,8,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step18039 : Forces 13 101 8 [1,4,0,0,7,0,0,0,3,6,0,2] [] Required := by
  refine splitGap ?_ step40076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40077⟩, step40078⟩, True.intro⟩, step40079⟩, step40080⟩, step40081⟩, True.intro⟩, True.intro⟩, step40082⟩, True.intro⟩
  decide +kernel

theorem step40083 : Forces 13 101 9 [1,4,0,0,0,7,0,0,3,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step40084 : Forces 13 101 9 [1,4,8,0,0,7,0,0,3,6,0,2] [] Required := by
  refine priced 9999 [(289,p 0x64c5a862d265528e62678c41862083102),(166,p 0x64c5a862d255320e61e68a41842082102),(578,p 0x64c5a862d255320e61e68841842082102),(165,p 0x64c5a862d25531ce61e68841842082102),(331,p 0x64c5a85ad24cf1ce61a2108),(289,p 0x62d644f1ce61a2108)] ?_
  decide +kernel

theorem step40085 : Forces 13 101 9 [1,4,0,8,0,7,0,0,3,6,0,2] [] Required := by
  refine priced 10005 [(313,p 0x64c5a862d265528e622394834518828c2),(312,p 0x64c5a862d255320e61e394824418820c2),(625,p 0x64c5a862d25531ce61e314824418820c2),(313,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step144373 : Forces 13 101 11 [1,4,0,0,8,7,0,0,3,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step144374 : Forces 13 101 11 [1,4,10,0,8,7,0,0,3,6,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step144375 : Forces 13 101 11 [1,4,0,10,8,7,0,0,3,6,0,2] [] Required := by
  refine priced 10000 [(500,p 0x3262d4316932a92730739439c834518828c2),(333,p 0x19316a18b4954c739839ca2c418820c2),(667,p 0x19316a18b4954c739839ca24318818c2)] ?_
  decide +kernel

theorem step222570 : Forces 13 101 12 [1,4,0,0,8,7,10,0,3,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step222571 : Forces 13 101 12 [1,4,11,0,8,7,10,0,3,6,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step222572 : Forces 13 101 12 [1,4,0,11,8,7,10,0,3,6,0,2] [] Required := by
  refine priced 10001 [(385,p 0xc98b50c5a4c94838a418420a34518828c2),(769,p 0x3262d431692a4a0e24418820c2),(384,p 0x3262d431692a420e24318818c2)] ?_
  decide +kernel

theorem step222573 : Forces 13 101 12 [1,4,0,0,8,7,10,11,3,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step222574 : Forces 13 101 12 [1,4,0,0,8,7,10,0,3,6,11,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step144376 : Forces 13 101 11 [1,4,0,0,8,7,10,0,3,6,0,2] [] Required := by
  refine splitGap ?_ step222570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222571⟩, step222572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222573⟩, True.intro⟩, True.intro⟩, step222574⟩, True.intro⟩
  decide +kernel

theorem step144377 : Forces 13 101 11 [1,4,0,0,8,7,0,10,3,6,0,2] [] Required := by
  refine priced 5001 [(521,p 0x3262d4316918b41524e60e728d2c518828c2),(104,p 0x3262d4316918b41524e60e728d1c318818c2)] ?_
  decide +kernel

theorem step144378 : Forces 13 101 11 [1,4,0,0,8,7,0,0,3,6,10,2] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step83474 : Forces 13 101 10 [1,4,0,0,8,7,0,0,3,6,0,2] [] Required := by
  refine splitGap ?_ step144373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144374⟩, step144375⟩, True.intro⟩, True.intro⟩, step144376⟩, step144377⟩, True.intro⟩, True.intro⟩, step144378⟩, True.intro⟩
  decide +kernel

theorem step40086 : Forces 13 101 9 [1,4,0,0,8,7,0,0,3,6,0,2] [] Required := by
  refine advance 8 10 ?_ step83474
  decide +kernel

theorem step40087 : Forces 13 101 9 [1,4,0,0,0,7,8,0,3,6,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5a862d254941c420c3cd24418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step40088 : Forces 13 101 9 [1,4,0,0,0,7,0,8,3,6,0,2] [] Required := by
  refine priced 10001 [(104,p 0x64c5a862d231682a51cc4cd34518828c2),(313,p 0x64c5a862d231682a49cc44d34518828c2),(104,p 0x64c5a862d231682a49cc44d2c418820c2),(729,p 0x64c5a862d231682649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step40089 : Forces 13 101 9 [1,4,0,0,0,7,0,0,3,6,8,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step18040 : Forces 13 101 8 [1,4,0,0,0,7,0,0,3,6,0,2] [] Required := by
  refine splitGap ?_ step40083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40084⟩, step40085⟩, step40086⟩, True.intro⟩, step40087⟩, step40088⟩, True.intro⟩, True.intro⟩, step40089⟩, True.intro⟩
  decide +kernel

theorem step18041 : Forces 13 101 8 [1,4,0,0,0,0,7,0,3,6,0,2] [] Required := by
  refine priced 10002 [(833,p 0xc98b50c5a4a9483913cd24418820c2),(834,p 0xc98b50c5a4a92838f3cd24418820c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step18042 : Forces 13 101 8 [1,4,0,0,0,0,0,7,3,6,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b50c5a462d055544d34518828c2)] ?_
  decide +kernel

theorem step18043 : Forces 13 101 8 [1,4,0,0,0,0,0,0,3,6,7,2] [] Required := by
  refine collision 8 10 10 12 9 ?_
  decide +kernel

theorem step8322 : Forces 13 101 7 [1,4,0,0,0,0,0,0,3,6,0,2] [] Required := by
  refine splitGap ?_ step18036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18037⟩, step18038⟩, step18039⟩, step18040⟩, step18041⟩, step18042⟩, True.intro⟩, True.intro⟩, step18043⟩, True.intro⟩
  decide +kernel

theorem step18044 : Forces 13 101 8 [1,4,0,0,0,0,0,0,3,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
