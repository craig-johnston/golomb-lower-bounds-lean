import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42736 : Forces 13 101 9 [1,0,0,7,0,4,0,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step150988 : Forces 13 101 11 [1,8,0,7,0,4,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step230644 : Forces 13 101 12 [1,8,10,7,0,4,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step230645 : Forces 13 101 12 [1,8,10,7,11,4,0,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step324807 : Forces 13 101 13 [1,8,10,7,0,4,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step324808 : Forces 13 101 13 [1,8,10,7,12,4,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step324809 : Forces 13 101 13 [1,8,10,7,0,4,11,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step324810 : Forces 13 101 13 [1,8,10,7,0,4,11,0,6,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step230646 : Forces 13 101 12 [1,8,10,7,0,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324808⟩, True.intro⟩, True.intro⟩, step324809⟩, True.intro⟩, step324810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230647 : Forces 13 101 12 [1,8,10,7,0,4,0,11,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step230648 : Forces 13 101 12 [1,8,10,7,0,4,0,0,6,11,3,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step150989 : Forces 13 101 11 [1,8,10,7,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230645⟩, True.intro⟩, step230646⟩, step230647⟩, True.intro⟩, step230648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230649 : Forces 13 101 12 [1,8,0,7,10,4,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step230650 : Forces 13 101 12 [1,8,11,7,10,4,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step324811 : Forces 13 101 13 [1,8,0,7,10,4,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step324812 : Forces 13 101 13 [1,8,12,7,10,4,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step391521 : Forces 13 101 14 [1,8,0,7,10,4,11,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step391522 : Forces 13 101 14 [1,8,13,7,10,4,11,12,6,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step391523 : Forces 13 101 14 [1,8,0,7,10,4,11,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324813 : Forces 13 101 13 [1,8,0,7,10,4,11,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step391521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324814 : Forces 13 101 13 [1,8,0,7,10,4,11,0,6,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230651 : Forces 13 101 12 [1,8,0,7,10,4,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324813⟩, True.intro⟩, step324814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230652 : Forces 13 101 12 [1,8,0,7,10,4,0,11,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step230653 : Forces 13 101 12 [1,8,0,7,10,4,0,0,6,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150990 : Forces 13 101 11 [1,8,0,7,10,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230651⟩, step230652⟩, True.intro⟩, step230653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230654 : Forces 13 101 12 [1,8,0,7,0,4,10,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step324815 : Forces 13 101 13 [1,8,11,7,0,4,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step324816 : Forces 13 101 13 [1,8,11,7,12,4,10,0,6,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step324817 : Forces 13 101 13 [1,8,11,7,0,4,10,12,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step324818 : Forces 13 101 13 [1,8,11,7,0,4,10,0,6,12,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step230655 : Forces 13 101 12 [1,8,11,7,0,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324816⟩, True.intro⟩, True.intro⟩, step324817⟩, True.intro⟩, step324818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324819 : Forces 13 101 13 [1,8,0,7,11,4,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step324820 : Forces 13 101 13 [1,8,12,7,11,4,10,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step324821 : Forces 13 101 13 [1,8,0,7,11,4,10,12,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step324822 : Forces 13 101 13 [1,8,0,7,11,4,10,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230656 : Forces 13 101 12 [1,8,0,7,11,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324821⟩, True.intro⟩, step324822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324823 : Forces 13 101 13 [1,8,0,7,0,4,10,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324824 : Forces 13 101 13 [1,8,12,7,0,4,10,11,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step391524 : Forces 13 101 14 [1,8,0,7,12,4,10,11,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step391525 : Forces 13 101 14 [1,8,13,7,12,4,10,11,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step391526 : Forces 13 101 14 [1,8,0,7,12,4,10,11,6,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step324825 : Forces 13 101 13 [1,8,0,7,12,4,10,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step391524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324826 : Forces 13 101 13 [1,8,0,7,0,4,10,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230657 : Forces 13 101 12 [1,8,0,7,0,4,10,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step324823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324824⟩, True.intro⟩, step324825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230658 : Forces 13 101 12 [1,8,0,7,0,4,10,0,6,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150991 : Forces 13 101 11 [1,8,0,7,0,4,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230655⟩, True.intro⟩, step230656⟩, True.intro⟩, True.intro⟩, step230657⟩, True.intro⟩, step230658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230659 : Forces 13 101 12 [1,8,0,7,0,4,0,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step324827 : Forces 13 101 13 [1,8,11,7,0,4,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324828 : Forces 13 101 13 [1,8,11,7,12,4,0,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step324829 : Forces 13 101 13 [1,8,11,7,0,4,12,10,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step324830 : Forces 13 101 13 [1,8,11,7,0,4,0,10,6,12,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step230660 : Forces 13 101 12 [1,8,11,7,0,4,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step324827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324828⟩, True.intro⟩, step324829⟩, True.intro⟩, True.intro⟩, step324830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324831 : Forces 13 101 13 [1,8,0,7,11,4,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step324832 : Forces 13 101 13 [1,8,12,7,11,4,0,10,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step324833 : Forces 13 101 13 [1,8,0,7,11,4,12,10,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step324834 : Forces 13 101 13 [1,8,0,7,11,4,0,10,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step230661 : Forces 13 101 12 [1,8,0,7,11,4,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step324831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324833⟩, True.intro⟩, True.intro⟩, step324834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324835 : Forces 13 101 13 [1,8,0,7,0,4,11,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324836 : Forces 13 101 13 [1,8,12,7,0,4,11,10,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step324837 : Forces 13 101 13 [1,8,0,7,12,4,11,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step324838 : Forces 13 101 13 [1,8,0,7,0,4,11,10,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230662 : Forces 13 101 12 [1,8,0,7,0,4,11,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step324835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324836⟩, True.intro⟩, step324837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230663 : Forces 13 101 12 [1,8,0,7,0,4,0,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step150992 : Forces 13 101 11 [1,8,0,7,0,4,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step230659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230660⟩, True.intro⟩, step230661⟩, True.intro⟩, step230662⟩, True.intro⟩, True.intro⟩, step230663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150993 : Forces 13 101 11 [1,8,0,7,0,4,0,0,6,10,3,2] [] Required := by
  refine priced 33 [(2,p 0x65320e61e314824418820c2),(5,p 0x4d11ce61a314824318818c2),(1,p 0x99e39cc34529018c6)] ?_
  decide +kernel

theorem step88624 : Forces 13 101 10 [1,8,0,7,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150989⟩, True.intro⟩, step150990⟩, True.intro⟩, step150991⟩, step150992⟩, True.intro⟩, step150993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42737 : Forces 13 101 9 [1,8,0,7,0,4,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88624
  decide +kernel

theorem step88625 : Forces 13 101 10 [1,0,8,7,0,4,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e622394814a3162882),(1,p 0x19314926990730f18a4122082),(1,p 0x314a2688e730d14a40e1882)] ?_
  decide +kernel

theorem step230664 : Forces 13 101 12 [1,9,8,7,0,4,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step230665 : Forces 13 101 12 [1,9,8,7,11,4,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step230666 : Forces 13 101 12 [1,9,8,7,0,4,11,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step230667 : Forces 13 101 12 [1,9,8,7,0,4,0,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step230668 : Forces 13 101 12 [1,9,8,7,0,4,0,0,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step150994 : Forces 13 101 11 [1,9,8,7,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230665⟩, True.intro⟩, step230666⟩, step230667⟩, True.intro⟩, step230668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88626 : Forces 13 101 10 [1,9,8,7,0,4,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150994
  decide +kernel

theorem step88627 : Forces 13 101 10 [1,0,8,7,9,4,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step88628 : Forces 13 101 10 [1,0,8,7,0,4,9,0,6,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step88629 : Forces 13 101 10 [1,0,8,7,0,4,0,9,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step88630 : Forces 13 101 10 [1,0,8,7,0,4,0,0,6,9,3,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step42738 : Forces 13 101 9 [1,0,8,7,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step88625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88626⟩, True.intro⟩, True.intro⟩, step88627⟩, True.intro⟩, step88628⟩, step88629⟩, True.intro⟩, step88630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88631 : Forces 13 101 10 [1,0,0,7,8,4,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step230669 : Forces 13 101 12 [1,9,0,7,8,4,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step230670 : Forces 13 101 12 [1,9,11,7,8,4,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step230671 : Forces 13 101 12 [1,9,0,7,8,4,11,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step230672 : Forces 13 101 12 [1,9,0,7,8,4,0,11,6,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step230673 : Forces 13 101 12 [1,9,0,7,8,4,0,0,6,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x133c739820c6)] ?_
  decide +kernel

theorem step150995 : Forces 13 101 11 [1,9,0,7,8,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230671⟩, step230672⟩, True.intro⟩, step230673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88632 : Forces 13 101 10 [1,9,0,7,8,4,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150995
  decide +kernel

theorem step88633 : Forces 13 101 10 [1,0,9,7,8,4,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step88634 : Forces 13 101 10 [1,0,0,7,8,4,9,0,6,0,3,2] [] Required := by
  refine priced 10005 [(83,p 0x19314932620e2d0612828941079a3082),(909,p 0xc98a49525071283084146922082),(413,p 0x3262924c841c48e1882)] ?_
  decide +kernel

theorem step88635 : Forces 13 101 10 [1,0,0,7,8,4,0,9,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step88636 : Forces 13 101 10 [1,0,0,7,8,4,0,0,6,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42739 : Forces 13 101 9 [1,0,0,7,8,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step88631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88632⟩, step88633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88634⟩, step88635⟩, True.intro⟩, step88636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88637 : Forces 13 101 10 [1,0,0,7,0,4,8,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step230674 : Forces 13 101 12 [1,9,0,7,0,4,8,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step391527 : Forces 13 101 14 [1,9,11,7,0,4,8,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391528 : Forces 13 101 14 [1,9,11,7,13,4,8,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step391529 : Forces 13 101 14 [1,9,11,7,0,4,8,13,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step391530 : Forces 13 101 14 [1,9,11,7,0,4,8,0,6,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step324839 : Forces 13 101 13 [1,9,11,7,0,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391528⟩, True.intro⟩, True.intro⟩, step391529⟩, True.intro⟩, step391530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230675 : Forces 13 101 12 [1,9,11,7,0,4,8,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step324839
  decide +kernel

theorem step391531 : Forces 13 101 14 [1,9,0,7,11,4,8,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391532 : Forces 13 101 14 [1,9,13,7,11,4,8,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step391533 : Forces 13 101 14 [1,9,0,7,11,4,8,13,6,0,3,2] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step391534 : Forces 13 101 14 [1,9,0,7,11,4,8,0,6,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step324840 : Forces 13 101 13 [1,9,0,7,11,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391533⟩, True.intro⟩, step391534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230676 : Forces 13 101 12 [1,9,0,7,11,4,8,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step324840
  decide +kernel

theorem step391535 : Forces 13 101 14 [1,9,0,7,0,4,8,11,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391536 : Forces 13 101 14 [1,9,13,7,0,4,8,11,6,0,3,2] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step391537 : Forces 13 101 14 [1,9,0,7,13,4,8,11,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step391538 : Forces 13 101 14 [1,9,0,7,0,4,8,11,6,13,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step324841 : Forces 13 101 13 [1,9,0,7,0,4,8,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step391535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391536⟩, True.intro⟩, step391537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230677 : Forces 13 101 12 [1,9,0,7,0,4,8,11,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step324841
  decide +kernel

theorem step230678 : Forces 13 101 12 [1,9,0,7,0,4,8,0,6,11,3,2] [] Required := by
  refine priced 16 [(1,p 0x2a4a0e25061e394824418820c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x26420e21061e314824318818c2)] ?_
  decide +kernel

theorem step150996 : Forces 13 101 11 [1,9,0,7,0,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step230674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230675⟩, True.intro⟩, step230676⟩, True.intro⟩, True.intro⟩, step230677⟩, True.intro⟩, step230678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88638 : Forces 13 101 10 [1,9,0,7,0,4,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150996
  decide +kernel

theorem step88639 : Forces 13 101 10 [1,0,9,7,0,4,8,0,6,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x193149264a0e25061e394818a3122082),(1111,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step88640 : Forces 13 101 10 [1,0,0,7,9,4,8,0,6,0,3,2] [] Required := by
  refine priced 10005 [(83,p 0x19314932620e2d0612828941079a3082),(909,p 0xc98a49525071283084146922082),(413,p 0x3262924c841c48e1882)] ?_
  decide +kernel

theorem step88641 : Forces 13 101 10 [1,0,0,7,0,4,8,9,6,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step88642 : Forces 13 101 10 [1,0,0,7,0,4,8,0,6,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42740 : Forces 13 101 9 [1,0,0,7,0,4,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step88637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88638⟩, step88639⟩, True.intro⟩, step88640⟩, True.intro⟩, True.intro⟩, step88641⟩, True.intro⟩, step88642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88643 : Forces 13 101 10 [1,0,0,7,0,4,0,8,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step230679 : Forces 13 101 12 [1,9,0,7,0,4,0,8,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step324842 : Forces 13 101 13 [1,9,11,7,0,4,0,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324843 : Forces 13 101 13 [1,9,11,7,12,4,0,8,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step324844 : Forces 13 101 13 [1,9,11,7,0,4,12,8,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step324845 : Forces 13 101 13 [1,9,11,7,0,4,0,8,6,12,3,2] [] Required := by
  refine collision 0 3 8 11 21 ?_
  decide +kernel

theorem step230680 : Forces 13 101 12 [1,9,11,7,0,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step324842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324843⟩, True.intro⟩, step324844⟩, True.intro⟩, True.intro⟩, step324845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230681 : Forces 13 101 12 [1,9,0,7,11,4,0,8,6,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step324846 : Forces 13 101 13 [1,9,0,7,0,4,11,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324847 : Forces 13 101 13 [1,9,12,7,0,4,11,8,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step324848 : Forces 13 101 13 [1,9,0,7,12,4,11,8,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step324849 : Forces 13 101 13 [1,9,0,7,0,4,11,8,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230682 : Forces 13 101 12 [1,9,0,7,0,4,11,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step324846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324847⟩, True.intro⟩, step324848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230683 : Forces 13 101 12 [1,9,0,7,0,4,0,8,6,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step150997 : Forces 13 101 11 [1,9,0,7,0,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step230679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230680⟩, True.intro⟩, step230681⟩, True.intro⟩, step230682⟩, True.intro⟩, True.intro⟩, step230683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88644 : Forces 13 101 10 [1,9,0,7,0,4,0,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150997
  decide +kernel

theorem step150998 : Forces 13 101 11 [1,0,9,7,0,4,0,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step324850 : Forces 13 101 13 [1,10,9,7,0,4,0,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324851 : Forces 13 101 13 [1,10,9,7,12,4,0,8,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step324852 : Forces 13 101 13 [1,10,9,7,0,4,12,8,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step324853 : Forces 13 101 13 [1,10,9,7,0,4,0,8,6,12,3,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step230684 : Forces 13 101 12 [1,10,9,7,0,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step324850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324851⟩, True.intro⟩, step324852⟩, True.intro⟩, True.intro⟩, step324853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150999 : Forces 13 101 11 [1,10,9,7,0,4,0,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230684
  decide +kernel

theorem step151000 : Forces 13 101 11 [1,0,9,7,10,4,0,8,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step151001 : Forces 13 101 11 [1,0,9,7,0,4,10,8,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step151002 : Forces 13 101 11 [1,0,9,7,0,4,0,8,6,10,3,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step88645 : Forces 13 101 10 [1,0,9,7,0,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step150998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150999⟩, True.intro⟩, True.intro⟩, step151000⟩, True.intro⟩, step151001⟩, True.intro⟩, True.intro⟩, step151002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88646 : Forces 13 101 10 [1,0,0,7,9,4,0,8,6,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step88647 : Forces 13 101 10 [1,0,0,7,0,4,9,8,6,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step88648 : Forces 13 101 10 [1,0,0,7,0,4,0,8,6,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42741 : Forces 13 101 9 [1,0,0,7,0,4,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step88643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88644⟩, step88645⟩, True.intro⟩, step88646⟩, True.intro⟩, step88647⟩, True.intro⟩, True.intro⟩, step88648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42742 : Forces 13 101 9 [1,0,0,7,0,4,0,0,6,8,3,2] [] Required := by
  refine priced 9998 [(833,p 0xca649cc3c72904922082),(1250,p 0x99e39cc34629048e1882)] ?_
  decide +kernel

theorem step19231 : Forces 13 101 8 [1,0,0,7,0,4,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42737⟩, step42738⟩, True.intro⟩, step42739⟩, True.intro⟩, step42740⟩, step42741⟩, True.intro⟩, step42742⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
