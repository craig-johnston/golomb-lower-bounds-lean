import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37290 : Forces 13 101 9 [1,5,0,0,0,3,0,0,4,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step138873 : Forces 13 101 11 [1,5,8,0,0,3,0,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step215977 : Forces 13 101 12 [1,5,8,10,0,3,0,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step215978 : Forces 13 101 12 [1,5,8,10,11,3,0,0,4,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step215979 : Forces 13 101 12 [1,5,8,10,0,3,11,0,4,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step308792 : Forces 13 101 13 [1,5,8,10,0,3,0,11,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308793 : Forces 13 101 13 [1,5,8,10,12,3,0,11,4,0,7,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step308794 : Forces 13 101 13 [1,5,8,10,0,3,12,11,4,0,7,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step308795 : Forces 13 101 13 [1,5,8,10,0,3,0,11,4,12,7,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step215980 : Forces 13 101 12 [1,5,8,10,0,3,0,11,4,0,7,2] [] Required := by
  refine splitGap ?_ step308792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308793⟩, True.intro⟩, step308794⟩, True.intro⟩, True.intro⟩, step308795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215981 : Forces 13 101 12 [1,5,8,10,0,3,0,0,4,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step138874 : Forces 13 101 11 [1,5,8,10,0,3,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step215977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215978⟩, True.intro⟩, step215979⟩, step215980⟩, True.intro⟩, step215981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138875 : Forces 13 101 11 [1,5,8,0,10,3,0,0,4,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step138876 : Forces 13 101 11 [1,5,8,0,0,3,10,0,4,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step138877 : Forces 13 101 11 [1,5,8,0,0,3,0,10,4,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step138878 : Forces 13 101 11 [1,5,8,0,0,3,0,0,4,10,7,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step78568 : Forces 13 101 10 [1,5,8,0,0,3,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step138873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138874⟩, step138875⟩, True.intro⟩, step138876⟩, step138877⟩, True.intro⟩, step138878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37291 : Forces 13 101 9 [1,5,8,0,0,3,0,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step78568
  decide +kernel

theorem step138879 : Forces 13 101 11 [1,5,0,8,0,3,0,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215982 : Forces 13 101 12 [1,5,10,8,0,3,0,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step215983 : Forces 13 101 12 [1,5,10,8,11,3,0,0,4,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step308796 : Forces 13 101 13 [1,5,10,8,0,3,11,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step308797 : Forces 13 101 13 [1,5,10,8,12,3,11,0,4,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step308798 : Forces 13 101 13 [1,5,10,8,0,3,11,12,4,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step308799 : Forces 13 101 13 [1,5,10,8,0,3,11,0,4,12,7,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step215984 : Forces 13 101 12 [1,5,10,8,0,3,11,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step308796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308797⟩, True.intro⟩, True.intro⟩, step308798⟩, True.intro⟩, step308799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215985 : Forces 13 101 12 [1,5,10,8,0,3,0,11,4,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step215986 : Forces 13 101 12 [1,5,10,8,0,3,0,0,4,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step138880 : Forces 13 101 11 [1,5,10,8,0,3,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step215982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215983⟩, True.intro⟩, step215984⟩, step215985⟩, True.intro⟩, step215986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215987 : Forces 13 101 12 [1,5,0,8,10,3,0,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step215988 : Forces 13 101 12 [1,5,11,8,10,3,0,0,4,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step308800 : Forces 13 101 13 [1,5,0,8,10,3,11,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step308801 : Forces 13 101 13 [1,5,12,8,10,3,11,0,4,0,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step308802 : Forces 13 101 13 [1,5,0,8,10,3,11,12,4,0,7,2] [] Required := by
  refine priced 10002 [(645,p 0x19314918a40a51c528c34618830c2),(323,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step308803 : Forces 13 101 13 [1,5,0,8,10,3,11,0,4,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step215989 : Forces 13 101 12 [1,5,0,8,10,3,11,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step308800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308802⟩, True.intro⟩, step308803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308804 : Forces 13 101 13 [1,5,0,8,10,3,0,11,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step308805 : Forces 13 101 13 [1,5,12,8,10,3,0,11,4,0,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step308806 : Forces 13 101 13 [1,5,0,8,10,3,12,11,4,0,7,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step308807 : Forces 13 101 13 [1,5,0,8,10,3,0,11,4,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step215990 : Forces 13 101 12 [1,5,0,8,10,3,0,11,4,0,7,2] [] Required := by
  refine splitGap ?_ step308804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308806⟩, True.intro⟩, True.intro⟩, step308807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215991 : Forces 13 101 12 [1,5,0,8,10,3,0,0,4,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step138881 : Forces 13 101 11 [1,5,0,8,10,3,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step215987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215989⟩, step215990⟩, True.intro⟩, step215991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215992 : Forces 13 101 12 [1,5,0,8,0,3,10,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step308808 : Forces 13 101 13 [1,5,11,8,0,3,10,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step308809 : Forces 13 101 13 [1,5,11,8,12,3,10,0,4,0,7,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step308810 : Forces 13 101 13 [1,5,11,8,0,3,10,12,4,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step308811 : Forces 13 101 13 [1,5,11,8,0,3,10,0,4,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step215993 : Forces 13 101 12 [1,5,11,8,0,3,10,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step308808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308809⟩, True.intro⟩, True.intro⟩, step308810⟩, True.intro⟩, step308811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308812 : Forces 13 101 13 [1,5,0,8,11,3,10,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step308813 : Forces 13 101 13 [1,5,12,8,11,3,10,0,4,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step308814 : Forces 13 101 13 [1,5,0,8,11,3,10,12,4,0,7,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step308815 : Forces 13 101 13 [1,5,0,8,11,3,10,0,4,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step215994 : Forces 13 101 12 [1,5,0,8,11,3,10,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step308812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308814⟩, True.intro⟩, step308815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308816 : Forces 13 101 13 [1,5,0,8,0,3,10,11,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step308817 : Forces 13 101 13 [1,5,12,8,0,3,10,11,4,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step308818 : Forces 13 101 13 [1,5,0,8,12,3,10,11,4,0,7,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step308819 : Forces 13 101 13 [1,5,0,8,0,3,10,11,4,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step215995 : Forces 13 101 12 [1,5,0,8,0,3,10,11,4,0,7,2] [] Required := by
  refine splitGap ?_ step308816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308817⟩, True.intro⟩, step308818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308820 : Forces 13 101 13 [1,5,0,8,0,3,10,0,4,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step308821 : Forces 13 101 13 [1,5,12,8,0,3,10,0,4,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step308822 : Forces 13 101 13 [1,5,0,8,12,3,10,0,4,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step308823 : Forces 13 101 13 [1,5,0,8,0,3,10,12,4,11,7,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step215996 : Forces 13 101 12 [1,5,0,8,0,3,10,0,4,11,7,2] [] Required := by
  refine splitGap ?_ step308820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308821⟩, True.intro⟩, step308822⟩, True.intro⟩, True.intro⟩, step308823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138882 : Forces 13 101 11 [1,5,0,8,0,3,10,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step215992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215993⟩, True.intro⟩, step215994⟩, True.intro⟩, True.intro⟩, step215995⟩, True.intro⟩, step215996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215997 : Forces 13 101 12 [1,5,0,8,0,3,0,10,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308824 : Forces 13 101 13 [1,5,11,8,0,3,0,10,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308825 : Forces 13 101 13 [1,5,11,8,12,3,0,10,4,0,7,2] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520a94730939439c8),(323,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step308826 : Forces 13 101 13 [1,5,11,8,0,3,12,10,4,0,7,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step308827 : Forces 13 101 13 [1,5,11,8,0,3,0,10,4,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step215998 : Forces 13 101 12 [1,5,11,8,0,3,0,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step308824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308825⟩, True.intro⟩, step308826⟩, True.intro⟩, True.intro⟩, step308827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215999 : Forces 13 101 12 [1,5,0,8,11,3,0,10,4,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step216000 : Forces 13 101 12 [1,5,0,8,0,3,11,10,4,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step216001 : Forces 13 101 12 [1,5,0,8,0,3,0,10,4,11,7,2] [] Required := by
  refine priced 9997 [(235,p 0x1528e626414834618830c2),(118,p 0x1524e622394834618830c2),(823,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step138883 : Forces 13 101 11 [1,5,0,8,0,3,0,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step215997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215998⟩, True.intro⟩, step215999⟩, True.intro⟩, step216000⟩, True.intro⟩, True.intro⟩, step216001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216002 : Forces 13 101 12 [1,5,0,8,0,3,0,0,4,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216003 : Forces 13 101 12 [1,5,11,8,0,3,0,0,4,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step216004 : Forces 13 101 12 [1,5,0,8,11,3,0,0,4,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step216005 : Forces 13 101 12 [1,5,0,8,0,3,11,0,4,10,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step216006 : Forces 13 101 12 [1,5,0,8,0,3,0,11,4,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step138884 : Forces 13 101 11 [1,5,0,8,0,3,0,0,4,10,7,2] [] Required := by
  refine splitGap ?_ step216002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216003⟩, True.intro⟩, step216004⟩, True.intro⟩, step216005⟩, step216006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78569 : Forces 13 101 10 [1,5,0,8,0,3,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step138879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138880⟩, True.intro⟩, step138881⟩, True.intro⟩, step138882⟩, step138883⟩, True.intro⟩, step138884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37292 : Forces 13 101 9 [1,5,0,8,0,3,0,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step78569
  decide +kernel

theorem step138885 : Forces 13 101 11 [1,5,0,0,8,3,0,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step308828 : Forces 13 101 13 [1,5,10,0,8,3,0,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step308829 : Forces 13 101 13 [1,5,10,12,8,3,0,0,4,0,7,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step308830 : Forces 13 101 13 [1,5,10,0,8,3,12,0,4,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step308831 : Forces 13 101 13 [1,5,10,0,8,3,0,12,4,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step308832 : Forces 13 101 13 [1,5,10,0,8,3,0,0,4,12,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step216007 : Forces 13 101 12 [1,5,10,0,8,3,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step308828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308829⟩, True.intro⟩, True.intro⟩, step308830⟩, step308831⟩, True.intro⟩, step308832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138886 : Forces 13 101 11 [1,5,10,0,8,3,0,0,4,0,7,2] [] Required := by
  refine advance 4 6 ?_ step216007
  decide +kernel

theorem step308833 : Forces 13 101 13 [1,5,0,10,8,3,0,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step308834 : Forces 13 101 13 [1,5,12,10,8,3,0,0,4,0,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step380830 : Forces 13 101 14 [1,5,0,10,8,3,12,0,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step380831 : Forces 13 101 14 [1,5,13,10,8,3,12,0,4,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step380832 : Forces 13 101 14 [1,5,0,10,8,3,12,13,4,0,7,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c528c34618830c2),(277,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step420379 : Forces 13 101 15 [1,5,0,10,8,3,12,0,4,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step420380 : Forces 13 101 15 [1,5,14,10,8,3,12,0,4,13,7,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step420381 : Forces 13 101 15 [1,5,0,10,8,3,12,14,4,13,7,2] [] Required := by
  refine collision 6 8 8 12 26 ?_
  decide +kernel

theorem step380833 : Forces 13 101 14 [1,5,0,10,8,3,12,0,4,13,7,2] [] Required := by
  refine splitGap ?_ step420379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308835 : Forces 13 101 13 [1,5,0,10,8,3,12,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step380830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380832⟩, True.intro⟩, step380833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380834 : Forces 13 101 14 [1,5,0,10,8,3,0,12,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step380835 : Forces 13 101 14 [1,5,13,10,8,3,0,12,4,0,7,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step380836 : Forces 13 101 14 [1,5,0,10,8,3,13,12,4,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step420382 : Forces 13 101 15 [1,5,0,10,8,3,0,12,4,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step420383 : Forces 13 101 15 [1,5,14,10,8,3,0,12,4,13,7,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step420384 : Forces 13 101 15 [1,5,0,10,8,3,14,12,4,13,7,2] [] Required := by
  refine collision 6 8 8 12 26 ?_
  decide +kernel

theorem step380837 : Forces 13 101 14 [1,5,0,10,8,3,0,12,4,13,7,2] [] Required := by
  refine splitGap ?_ step420382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308836 : Forces 13 101 13 [1,5,0,10,8,3,0,12,4,0,7,2] [] Required := by
  refine splitGap ?_ step380834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380836⟩, True.intro⟩, True.intro⟩, step380837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308837 : Forces 13 101 13 [1,5,0,10,8,3,0,0,4,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step216008 : Forces 13 101 12 [1,5,0,10,8,3,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step308833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308835⟩, step308836⟩, True.intro⟩, step308837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138887 : Forces 13 101 11 [1,5,0,10,8,3,0,0,4,0,7,2] [] Required := by
  refine advance 4 6 ?_ step216008
  decide +kernel

theorem step308838 : Forces 13 101 13 [1,5,0,0,8,3,10,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step420385 : Forces 13 101 15 [1,5,12,0,8,3,10,0,4,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step439407 : Forces 13 101 16 [1,5,12,14,8,3,10,0,4,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439408 : Forces 13 101 16 [1,5,12,14,8,3,10,15,4,0,7,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step439409 : Forces 13 101 16 [1,5,12,14,8,3,10,0,4,15,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step420386 : Forces 13 101 15 [1,5,12,14,8,3,10,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step439407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439408⟩, True.intro⟩, step439409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420387 : Forces 13 101 15 [1,5,12,0,8,3,10,14,4,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step420388 : Forces 13 101 15 [1,5,12,0,8,3,10,0,4,14,7,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step380838 : Forces 13 101 14 [1,5,12,0,8,3,10,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step420385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420387⟩, True.intro⟩, step420388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308839 : Forces 13 101 13 [1,5,12,0,8,3,10,0,4,0,7,2] [] Required := by
  refine advance 5 7 ?_ step380838
  decide +kernel

theorem step420389 : Forces 13 101 15 [1,5,0,12,8,3,10,0,4,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step420390 : Forces 13 101 15 [1,5,14,12,8,3,10,0,4,0,7,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step420391 : Forces 13 101 15 [1,5,0,12,8,3,10,14,4,0,7,2] [] Required := by
  refine priced 10002 [(370,p 0x326292314818a38c518528a3c718838c2),(371,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step420392 : Forces 13 101 15 [1,5,0,12,8,3,10,0,4,14,7,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step380839 : Forces 13 101 14 [1,5,0,12,8,3,10,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step420389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420391⟩, True.intro⟩, step420392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308840 : Forces 13 101 13 [1,5,0,12,8,3,10,0,4,0,7,2] [] Required := by
  refine advance 5 7 ?_ step380839
  decide +kernel

theorem step420393 : Forces 13 101 15 [1,5,0,0,8,3,10,12,4,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step439410 : Forces 13 101 16 [1,5,14,0,8,3,10,12,4,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439411 : Forces 13 101 16 [1,5,14,15,8,3,10,12,4,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step439412 : Forces 13 101 16 [1,5,14,0,8,3,10,12,4,15,7,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step420394 : Forces 13 101 15 [1,5,14,0,8,3,10,12,4,0,7,2] [] Required := by
  refine splitGap ?_ step439410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420395 : Forces 13 101 15 [1,5,0,14,8,3,10,12,4,0,7,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step420396 : Forces 13 101 15 [1,5,0,0,8,3,10,12,4,14,7,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step380840 : Forces 13 101 14 [1,5,0,0,8,3,10,12,4,0,7,2] [] Required := by
  refine splitGap ?_ step420393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420394⟩, step420395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308841 : Forces 13 101 13 [1,5,0,0,8,3,10,12,4,0,7,2] [] Required := by
  refine advance 5 7 ?_ step380840
  decide +kernel

theorem step308842 : Forces 13 101 13 [1,5,0,0,8,3,10,0,4,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step216009 : Forces 13 101 12 [1,5,0,0,8,3,10,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step308838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308839⟩, step308840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308841⟩, True.intro⟩, step308842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138888 : Forces 13 101 11 [1,5,0,0,8,3,10,0,4,0,7,2] [] Required := by
  refine advance 4 6 ?_ step216009
  decide +kernel

theorem step308843 : Forces 13 101 13 [1,5,0,0,8,3,0,10,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step380841 : Forces 13 101 14 [1,5,12,0,8,3,0,10,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380842 : Forces 13 101 14 [1,5,12,13,8,3,0,10,4,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step439413 : Forces 13 101 16 [1,5,12,0,8,3,13,10,4,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439414 : Forces 13 101 16 [1,5,12,15,8,3,13,10,4,0,7,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step439415 : Forces 13 101 16 [1,5,12,0,8,3,13,10,4,15,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step420397 : Forces 13 101 15 [1,5,12,0,8,3,13,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step439413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380843 : Forces 13 101 14 [1,5,12,0,8,3,13,10,4,0,7,2] [] Required := by
  refine advance 7 9 ?_ step420397
  decide +kernel

theorem step380844 : Forces 13 101 14 [1,5,12,0,8,3,0,10,4,13,7,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step308844 : Forces 13 101 13 [1,5,12,0,8,3,0,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step380841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380842⟩, True.intro⟩, True.intro⟩, step380843⟩, True.intro⟩, True.intro⟩, step380844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380845 : Forces 13 101 14 [1,5,0,12,8,3,0,10,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step380846 : Forces 13 101 14 [1,5,13,12,8,3,0,10,4,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step380847 : Forces 13 101 14 [1,5,0,12,8,3,13,10,4,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step380848 : Forces 13 101 14 [1,5,0,12,8,3,0,10,4,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step308845 : Forces 13 101 13 [1,5,0,12,8,3,0,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step380845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380847⟩, True.intro⟩, True.intro⟩, step380848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380849 : Forces 13 101 14 [1,5,0,0,8,3,12,10,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step447197 : Forces 13 101 17 [1,5,13,0,8,3,12,10,4,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447198 : Forces 13 101 17 [1,5,13,16,8,3,12,10,4,0,7,2] [] Required := by
  refine collision 2 4 5 9 29 ?_
  decide +kernel

theorem step447199 : Forces 13 101 17 [1,5,13,0,8,3,12,10,4,16,7,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step439416 : Forces 13 101 16 [1,5,13,0,8,3,12,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step447197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420398 : Forces 13 101 15 [1,5,13,0,8,3,12,10,4,0,7,2] [] Required := by
  refine advance 5 7 ?_ step439416
  decide +kernel

theorem step380850 : Forces 13 101 14 [1,5,13,0,8,3,12,10,4,0,7,2] [] Required := by
  refine advance 7 9 ?_ step420398
  decide +kernel

theorem step380851 : Forces 13 101 14 [1,5,0,13,8,3,12,10,4,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step380852 : Forces 13 101 14 [1,5,0,0,8,3,12,10,4,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step308846 : Forces 13 101 13 [1,5,0,0,8,3,12,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step380849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380850⟩, step380851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380853 : Forces 13 101 14 [1,5,0,0,8,3,0,10,4,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step380854 : Forces 13 101 14 [1,5,13,0,8,3,0,10,4,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step380855 : Forces 13 101 14 [1,5,0,13,8,3,0,10,4,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step380856 : Forces 13 101 14 [1,5,0,0,8,3,13,10,4,12,7,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step308847 : Forces 13 101 13 [1,5,0,0,8,3,0,10,4,12,7,2] [] Required := by
  refine splitGap ?_ step380853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380854⟩, step380855⟩, True.intro⟩, True.intro⟩, step380856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216010 : Forces 13 101 12 [1,5,0,0,8,3,0,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step308843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308844⟩, step308845⟩, True.intro⟩, True.intro⟩, step308846⟩, True.intro⟩, True.intro⟩, step308847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138889 : Forces 13 101 11 [1,5,0,0,8,3,0,10,4,0,7,2] [] Required := by
  refine advance 4 6 ?_ step216010
  decide +kernel

theorem step138890 : Forces 13 101 11 [1,5,0,0,8,3,0,0,4,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x55120e60e728d1c318818c2),(2,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step78570 : Forces 13 101 10 [1,5,0,0,8,3,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step138885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138886⟩, step138887⟩, True.intro⟩, True.intro⟩, step138888⟩, step138889⟩, True.intro⟩, step138890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37293 : Forces 13 101 9 [1,5,0,0,8,3,0,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step78570
  decide +kernel

theorem step138891 : Forces 13 101 11 [1,5,0,0,0,3,8,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step308848 : Forces 13 101 13 [1,5,10,0,0,3,8,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step380857 : Forces 13 101 14 [1,5,10,12,0,3,8,0,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step380858 : Forces 13 101 14 [1,5,10,12,13,3,8,0,4,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step380859 : Forces 13 101 14 [1,5,10,12,0,3,8,13,4,0,7,2] [] Required := by
  refine collision 0 4 5 9 28 ?_
  decide +kernel

theorem step380860 : Forces 13 101 14 [1,5,10,12,0,3,8,0,4,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step308849 : Forces 13 101 13 [1,5,10,12,0,3,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step380857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380858⟩, True.intro⟩, True.intro⟩, step380859⟩, True.intro⟩, step380860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308850 : Forces 13 101 13 [1,5,10,0,12,3,8,0,4,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step308851 : Forces 13 101 13 [1,5,10,0,0,3,8,12,4,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step308852 : Forces 13 101 13 [1,5,10,0,0,3,8,0,4,12,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step216011 : Forces 13 101 12 [1,5,10,0,0,3,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step308848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308849⟩, step308850⟩, True.intro⟩, True.intro⟩, step308851⟩, True.intro⟩, step308852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138892 : Forces 13 101 11 [1,5,10,0,0,3,8,0,4,0,7,2] [] Required := by
  refine advance 5 7 ?_ step216011
  decide +kernel

theorem step308853 : Forces 13 101 13 [1,5,0,10,0,3,8,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step380861 : Forces 13 101 14 [1,5,12,10,0,3,8,0,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step380862 : Forces 13 101 14 [1,5,12,10,13,3,8,0,4,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step380863 : Forces 13 101 14 [1,5,12,10,0,3,8,13,4,0,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step380864 : Forces 13 101 14 [1,5,12,10,0,3,8,0,4,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step308854 : Forces 13 101 13 [1,5,12,10,0,3,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step380861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380862⟩, True.intro⟩, True.intro⟩, step380863⟩, True.intro⟩, step380864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380865 : Forces 13 101 14 [1,5,0,10,12,3,8,0,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step380866 : Forces 13 101 14 [1,5,13,10,12,3,8,0,4,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step380867 : Forces 13 101 14 [1,5,0,10,12,3,8,13,4,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step380868 : Forces 13 101 14 [1,5,0,10,12,3,8,0,4,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step308855 : Forces 13 101 13 [1,5,0,10,12,3,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step380865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380867⟩, True.intro⟩, step380868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308856 : Forces 13 101 13 [1,5,0,10,0,3,8,12,4,0,7,2] [] Required := by
  refine priced 4998 [(128,p 0xc98a48c520628e31462649483c718838c2),(513,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step380869 : Forces 13 101 14 [1,5,0,10,0,3,8,0,4,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380870 : Forces 13 101 14 [1,5,13,10,0,3,8,0,4,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step380871 : Forces 13 101 14 [1,5,0,10,13,3,8,0,4,12,7,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step380872 : Forces 13 101 14 [1,5,0,10,0,3,8,13,4,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step308857 : Forces 13 101 13 [1,5,0,10,0,3,8,0,4,12,7,2] [] Required := by
  refine splitGap ?_ step380869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380870⟩, True.intro⟩, step380871⟩, True.intro⟩, True.intro⟩, step380872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216012 : Forces 13 101 12 [1,5,0,10,0,3,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step308853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308854⟩, True.intro⟩, step308855⟩, True.intro⟩, True.intro⟩, step308856⟩, True.intro⟩, step308857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138893 : Forces 13 101 11 [1,5,0,10,0,3,8,0,4,0,7,2] [] Required := by
  refine advance 5 7 ?_ step216012
  decide +kernel

theorem step308858 : Forces 13 101 13 [1,5,0,0,10,3,8,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step420399 : Forces 13 101 15 [1,5,12,0,10,3,8,0,4,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step439417 : Forces 13 101 16 [1,5,12,14,10,3,8,0,4,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439418 : Forces 13 101 16 [1,5,12,14,10,3,8,15,4,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step439419 : Forces 13 101 16 [1,5,12,14,10,3,8,0,4,15,7,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step420400 : Forces 13 101 15 [1,5,12,14,10,3,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step439417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439418⟩, True.intro⟩, step439419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420401 : Forces 13 101 15 [1,5,12,0,10,3,8,14,4,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step420402 : Forces 13 101 15 [1,5,12,0,10,3,8,0,4,14,7,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step380873 : Forces 13 101 14 [1,5,12,0,10,3,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step420399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420401⟩, True.intro⟩, step420402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308859 : Forces 13 101 13 [1,5,12,0,10,3,8,0,4,0,7,2] [] Required := by
  refine advance 4 6 ?_ step380873
  decide +kernel

theorem step420403 : Forces 13 101 15 [1,5,0,12,10,3,8,0,4,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step439420 : Forces 13 101 16 [1,5,14,12,10,3,8,0,4,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439421 : Forces 13 101 16 [1,5,14,12,10,3,8,15,4,0,7,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step439422 : Forces 13 101 16 [1,5,14,12,10,3,8,0,4,15,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step420404 : Forces 13 101 15 [1,5,14,12,10,3,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step439420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439421⟩, True.intro⟩, step439422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420405 : Forces 13 101 15 [1,5,0,12,10,3,8,14,4,0,7,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step420406 : Forces 13 101 15 [1,5,0,12,10,3,8,0,4,14,7,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step380874 : Forces 13 101 14 [1,5,0,12,10,3,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step420403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420405⟩, True.intro⟩, step420406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308860 : Forces 13 101 13 [1,5,0,12,10,3,8,0,4,0,7,2] [] Required := by
  refine advance 4 6 ?_ step380874
  decide +kernel

theorem step308861 : Forces 13 101 13 [1,5,0,0,10,3,8,12,4,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x19314914a40f24418820c2),(1428,p 0x18c6)] ?_
  decide +kernel

theorem step308862 : Forces 13 101 13 [1,5,0,0,10,3,8,0,4,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step216013 : Forces 13 101 12 [1,5,0,0,10,3,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step308858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308859⟩, step308860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308861⟩, True.intro⟩, step308862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138894 : Forces 13 101 11 [1,5,0,0,10,3,8,0,4,0,7,2] [] Required := by
  refine advance 5 7 ?_ step216013
  decide +kernel

theorem step138895 : Forces 13 101 11 [1,5,0,0,0,3,8,10,4,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c524529044d24418820c2),(1428,p 0x59218c6)] ?_
  decide +kernel

theorem step138896 : Forces 13 101 11 [1,5,0,0,0,3,8,0,4,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x54941c4a0c3cf24418820c2),(1,p 0x26420e3cb24318818c2)] ?_
  decide +kernel

theorem step78571 : Forces 13 101 10 [1,5,0,0,0,3,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step138891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138892⟩, step138893⟩, step138894⟩, True.intro⟩, True.intro⟩, step138895⟩, True.intro⟩, step138896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37294 : Forces 13 101 9 [1,5,0,0,0,3,8,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step78571
  decide +kernel

theorem step138897 : Forces 13 101 11 [1,5,0,0,0,3,0,8,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step216014 : Forces 13 101 12 [1,5,10,0,0,3,0,8,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step380875 : Forces 13 101 14 [1,5,10,11,0,3,0,8,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step380876 : Forces 13 101 14 [1,5,10,11,13,3,0,8,4,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step380877 : Forces 13 101 14 [1,5,10,11,0,3,13,8,4,0,7,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step380878 : Forces 13 101 14 [1,5,10,11,0,3,0,8,4,13,7,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step308863 : Forces 13 101 13 [1,5,10,11,0,3,0,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step380875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380876⟩, True.intro⟩, step380877⟩, True.intro⟩, True.intro⟩, step380878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216015 : Forces 13 101 12 [1,5,10,11,0,3,0,8,4,0,7,2] [] Required := by
  refine advance 7 9 ?_ step308863
  decide +kernel

theorem step380879 : Forces 13 101 14 [1,5,10,0,11,3,0,8,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380880 : Forces 13 101 14 [1,5,10,13,11,3,0,8,4,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step380881 : Forces 13 101 14 [1,5,10,0,11,3,13,8,4,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step380882 : Forces 13 101 14 [1,5,10,0,11,3,0,8,4,13,7,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468a41842082102),(1,p 0x2108)] ?_
  decide +kernel

theorem step308864 : Forces 13 101 13 [1,5,10,0,11,3,0,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step380879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380880⟩, True.intro⟩, True.intro⟩, step380881⟩, True.intro⟩, True.intro⟩, step380882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216016 : Forces 13 101 12 [1,5,10,0,11,3,0,8,4,0,7,2] [] Required := by
  refine advance 7 9 ?_ step308864
  decide +kernel

theorem step216017 : Forces 13 101 12 [1,5,10,0,0,3,11,8,4,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x32629229481e68841842082102),(2,p 0x294a1a2108)] ?_
  decide +kernel

theorem step216018 : Forces 13 101 12 [1,5,10,0,0,3,0,8,4,11,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step138898 : Forces 13 101 11 [1,5,10,0,0,3,0,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step216014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216015⟩, step216016⟩, True.intro⟩, step216017⟩, True.intro⟩, True.intro⟩, step216018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216019 : Forces 13 101 12 [1,5,0,10,0,3,0,8,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step380883 : Forces 13 101 14 [1,5,11,10,0,3,0,8,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step380884 : Forces 13 101 14 [1,5,11,10,13,3,0,8,4,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step380885 : Forces 13 101 14 [1,5,11,10,0,3,13,8,4,0,7,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step380886 : Forces 13 101 14 [1,5,11,10,0,3,0,8,4,13,7,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step308865 : Forces 13 101 13 [1,5,11,10,0,3,0,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step380883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380884⟩, True.intro⟩, step380885⟩, True.intro⟩, True.intro⟩, step380886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216020 : Forces 13 101 12 [1,5,11,10,0,3,0,8,4,0,7,2] [] Required := by
  refine advance 7 9 ?_ step308865
  decide +kernel

theorem step380887 : Forces 13 101 14 [1,5,0,10,11,3,0,8,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step380888 : Forces 13 101 14 [1,5,13,10,11,3,0,8,4,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step380889 : Forces 13 101 14 [1,5,0,10,11,3,13,8,4,0,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step380890 : Forces 13 101 14 [1,5,0,10,11,3,0,8,4,13,7,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step308866 : Forces 13 101 13 [1,5,0,10,11,3,0,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step380887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380889⟩, True.intro⟩, True.intro⟩, step380890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216021 : Forces 13 101 12 [1,5,0,10,11,3,0,8,4,0,7,2] [] Required := by
  refine advance 7 9 ?_ step308866
  decide +kernel

theorem step380891 : Forces 13 101 14 [1,5,0,10,0,3,11,8,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380892 : Forces 13 101 14 [1,5,13,10,0,3,11,8,4,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step380893 : Forces 13 101 14 [1,5,0,10,13,3,11,8,4,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step380894 : Forces 13 101 14 [1,5,0,10,0,3,11,8,4,13,7,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step308867 : Forces 13 101 13 [1,5,0,10,0,3,11,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step380891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380892⟩, True.intro⟩, step380893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216022 : Forces 13 101 12 [1,5,0,10,0,3,11,8,4,0,7,2] [] Required := by
  refine advance 7 9 ?_ step308867
  decide +kernel

theorem step216023 : Forces 13 101 12 [1,5,0,10,0,3,0,8,4,11,7,2] [] Required := by
  refine priced 9997 [(235,p 0x1528e626414834618830c2),(118,p 0x1524e622394834618830c2),(823,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step138899 : Forces 13 101 11 [1,5,0,10,0,3,0,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step216019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216020⟩, True.intro⟩, step216021⟩, True.intro⟩, step216022⟩, True.intro⟩, True.intro⟩, step216023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216024 : Forces 13 101 12 [1,5,0,0,10,3,0,8,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step420407 : Forces 13 101 15 [1,5,11,0,10,3,0,8,4,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step439423 : Forces 13 101 16 [1,5,11,14,10,3,0,8,4,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step439424 : Forces 13 101 16 [1,5,11,14,10,3,15,8,4,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step439425 : Forces 13 101 16 [1,5,11,14,10,3,0,8,4,15,7,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step420408 : Forces 13 101 15 [1,5,11,14,10,3,0,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step439423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439424⟩, True.intro⟩, True.intro⟩, step439425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420409 : Forces 13 101 15 [1,5,11,0,10,3,14,8,4,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step439426 : Forces 13 101 16 [1,5,11,0,10,3,0,8,4,14,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step439427 : Forces 13 101 16 [1,5,11,15,10,3,0,8,4,14,7,2] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step439428 : Forces 13 101 16 [1,5,11,0,10,3,15,8,4,14,7,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step420410 : Forces 13 101 15 [1,5,11,0,10,3,0,8,4,14,7,2] [] Required := by
  refine splitGap ?_ step439426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439427⟩, True.intro⟩, True.intro⟩, step439428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380895 : Forces 13 101 14 [1,5,11,0,10,3,0,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step420407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420408⟩, True.intro⟩, True.intro⟩, step420409⟩, True.intro⟩, True.intro⟩, step420410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308868 : Forces 13 101 13 [1,5,11,0,10,3,0,8,4,0,7,2] [] Required := by
  refine advance 4 6 ?_ step380895
  decide +kernel

theorem step216025 : Forces 13 101 12 [1,5,11,0,10,3,0,8,4,0,7,2] [] Required := by
  refine advance 7 9 ?_ step308868
  decide +kernel

theorem step420411 : Forces 13 101 15 [1,5,0,11,10,3,0,8,4,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step420412 : Forces 13 101 15 [1,5,14,11,10,3,0,8,4,0,7,2] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730939439c8),(172,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step420413 : Forces 13 101 15 [1,5,0,11,10,3,14,8,4,0,7,2] [] Required := by
  refine priced 10002 [(370,p 0x326292314818a38c518528a3c718838c2),(371,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step420414 : Forces 13 101 15 [1,5,0,11,10,3,0,8,4,14,7,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step380896 : Forces 13 101 14 [1,5,0,11,10,3,0,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step420411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420413⟩, True.intro⟩, True.intro⟩, step420414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308869 : Forces 13 101 13 [1,5,0,11,10,3,0,8,4,0,7,2] [] Required := by
  refine advance 4 6 ?_ step380896
  decide +kernel

theorem step216026 : Forces 13 101 12 [1,5,0,11,10,3,0,8,4,0,7,2] [] Required := by
  refine advance 7 9 ?_ step308869
  decide +kernel

theorem step216027 : Forces 13 101 12 [1,5,0,0,10,3,11,8,4,0,7,2] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520628e314614a2933c618830c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step216028 : Forces 13 101 12 [1,5,0,0,10,3,0,8,4,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step138900 : Forces 13 101 11 [1,5,0,0,10,3,0,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step216024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216025⟩, step216026⟩, True.intro⟩, True.intro⟩, step216027⟩, True.intro⟩, True.intro⟩, step216028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138901 : Forces 13 101 11 [1,5,0,0,0,3,10,8,4,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c524529044d24418820c2),(1428,p 0x59218c6)] ?_
  decide +kernel

theorem step138902 : Forces 13 101 11 [1,5,0,0,0,3,0,8,4,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step78572 : Forces 13 101 10 [1,5,0,0,0,3,0,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step138897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138898⟩, step138899⟩, step138900⟩, True.intro⟩, step138901⟩, True.intro⟩, True.intro⟩, step138902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37295 : Forces 13 101 9 [1,5,0,0,0,3,0,8,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step78572
  decide +kernel

theorem step37296 : Forces 13 101 9 [1,5,0,0,0,3,0,0,4,8,7,2] [] Required := by
  refine priced 10000 [(833,p 0xaa641cc3cd24418820c2),(834,p 0xaa241cc3cd24318818c2),(416,p 0x99e39cc34d24318818c2)] ?_
  decide +kernel

theorem step16715 : Forces 13 101 8 [1,5,0,0,0,3,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step37290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37291⟩, step37292⟩, step37293⟩, True.intro⟩, step37294⟩, step37295⟩, True.intro⟩, step37296⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
