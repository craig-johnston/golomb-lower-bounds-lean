import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42606 : Forces 13 101 9 [1,0,0,6,0,4,0,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step150688 : Forces 13 101 11 [1,8,0,6,0,4,0,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229980 : Forces 13 101 12 [1,8,10,6,0,4,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step229981 : Forces 13 101 12 [1,8,10,6,11,4,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step323900 : Forces 13 101 13 [1,8,10,6,0,4,11,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323901 : Forces 13 101 13 [1,8,10,6,12,4,11,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step323902 : Forces 13 101 13 [1,8,10,6,0,4,11,12,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step323903 : Forces 13 101 13 [1,8,10,6,0,4,11,0,7,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229982 : Forces 13 101 12 [1,8,10,6,0,4,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step323900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323901⟩, True.intro⟩, True.intro⟩, step323902⟩, True.intro⟩, step323903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229983 : Forces 13 101 12 [1,8,10,6,0,4,0,11,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step229984 : Forces 13 101 12 [1,8,10,6,0,4,0,0,7,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step150689 : Forces 13 101 11 [1,8,10,6,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step229980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229981⟩, True.intro⟩, step229982⟩, step229983⟩, True.intro⟩, step229984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229985 : Forces 13 101 12 [1,8,0,6,10,4,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step229986 : Forces 13 101 12 [1,8,11,6,10,4,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step323904 : Forces 13 101 13 [1,8,0,6,10,4,11,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step323905 : Forces 13 101 13 [1,8,12,6,10,4,11,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step390830 : Forces 13 101 14 [1,8,0,6,10,4,11,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390831 : Forces 13 101 14 [1,8,13,6,10,4,11,12,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step390832 : Forces 13 101 14 [1,8,0,6,10,4,11,12,7,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step323906 : Forces 13 101 13 [1,8,0,6,10,4,11,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step390830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323907 : Forces 13 101 13 [1,8,0,6,10,4,11,0,7,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229987 : Forces 13 101 12 [1,8,0,6,10,4,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step323904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323906⟩, True.intro⟩, step323907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323908 : Forces 13 101 13 [1,8,0,6,10,4,0,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step323909 : Forces 13 101 13 [1,8,12,6,10,4,0,11,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step323910 : Forces 13 101 13 [1,8,0,6,10,4,12,11,7,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step390833 : Forces 13 101 14 [1,8,0,6,10,4,0,11,7,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step390834 : Forces 13 101 14 [1,8,13,6,10,4,0,11,7,12,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step390835 : Forces 13 101 14 [1,8,0,6,10,4,13,11,7,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step323911 : Forces 13 101 13 [1,8,0,6,10,4,0,11,7,12,3,2] [] Required := by
  refine splitGap ?_ step390833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229988 : Forces 13 101 12 [1,8,0,6,10,4,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step323908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323910⟩, True.intro⟩, True.intro⟩, step323911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229989 : Forces 13 101 12 [1,8,0,6,10,4,0,0,7,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step150690 : Forces 13 101 11 [1,8,0,6,10,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step229985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229987⟩, step229988⟩, True.intro⟩, step229989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229990 : Forces 13 101 12 [1,8,0,6,0,4,10,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step323912 : Forces 13 101 13 [1,8,11,6,0,4,10,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323913 : Forces 13 101 13 [1,8,11,6,12,4,10,0,7,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step323914 : Forces 13 101 13 [1,8,11,6,0,4,10,12,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step323915 : Forces 13 101 13 [1,8,11,6,0,4,10,0,7,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step229991 : Forces 13 101 12 [1,8,11,6,0,4,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step323912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323913⟩, True.intro⟩, True.intro⟩, step323914⟩, True.intro⟩, step323915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323916 : Forces 13 101 13 [1,8,0,6,11,4,10,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step323917 : Forces 13 101 13 [1,8,12,6,11,4,10,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step390836 : Forces 13 101 14 [1,8,0,6,11,4,10,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390837 : Forces 13 101 14 [1,8,13,6,11,4,10,12,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step390838 : Forces 13 101 14 [1,8,0,6,11,4,10,12,7,13,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step323918 : Forces 13 101 13 [1,8,0,6,11,4,10,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step390836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323919 : Forces 13 101 13 [1,8,0,6,11,4,10,0,7,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step229992 : Forces 13 101 12 [1,8,0,6,11,4,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step323916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323918⟩, True.intro⟩, step323919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323920 : Forces 13 101 13 [1,8,0,6,0,4,10,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323921 : Forces 13 101 13 [1,8,12,6,0,4,10,11,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step323922 : Forces 13 101 13 [1,8,0,6,12,4,10,11,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step323923 : Forces 13 101 13 [1,8,0,6,0,4,10,11,7,12,3,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step229993 : Forces 13 101 12 [1,8,0,6,0,4,10,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step323920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323921⟩, True.intro⟩, step323922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229994 : Forces 13 101 12 [1,8,0,6,0,4,10,0,7,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150691 : Forces 13 101 11 [1,8,0,6,0,4,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step229990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229991⟩, True.intro⟩, step229992⟩, True.intro⟩, True.intro⟩, step229993⟩, True.intro⟩, step229994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229995 : Forces 13 101 12 [1,8,0,6,0,4,0,10,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229996 : Forces 13 101 12 [1,8,11,6,0,4,0,10,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step229997 : Forces 13 101 12 [1,8,0,6,11,4,0,10,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step323924 : Forces 13 101 13 [1,8,0,6,0,4,11,10,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323925 : Forces 13 101 13 [1,8,12,6,0,4,11,10,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step390839 : Forces 13 101 14 [1,8,0,6,12,4,11,10,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390840 : Forces 13 101 14 [1,8,13,6,12,4,11,10,7,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step390841 : Forces 13 101 14 [1,8,0,6,12,4,11,10,7,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step323926 : Forces 13 101 13 [1,8,0,6,12,4,11,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step390839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323927 : Forces 13 101 13 [1,8,0,6,0,4,11,10,7,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229998 : Forces 13 101 12 [1,8,0,6,0,4,11,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step323924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323925⟩, True.intro⟩, step323926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229999 : Forces 13 101 12 [1,8,0,6,0,4,0,10,7,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step150692 : Forces 13 101 11 [1,8,0,6,0,4,0,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step229995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229996⟩, True.intro⟩, step229997⟩, True.intro⟩, step229998⟩, True.intro⟩, True.intro⟩, step229999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230000 : Forces 13 101 12 [1,8,0,6,0,4,0,0,7,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step230001 : Forces 13 101 12 [1,8,11,6,0,4,0,0,7,10,3,2] [] Required := by
  refine collision 0 3 8 11 20 ?_
  decide +kernel

theorem step230002 : Forces 13 101 12 [1,8,0,6,11,4,0,0,7,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step230003 : Forces 13 101 12 [1,8,0,6,0,4,11,0,7,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step230004 : Forces 13 101 12 [1,8,0,6,0,4,0,11,7,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step150693 : Forces 13 101 11 [1,8,0,6,0,4,0,0,7,10,3,2] [] Required := by
  refine splitGap ?_ step230000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230001⟩, True.intro⟩, step230002⟩, True.intro⟩, step230003⟩, step230004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88274 : Forces 13 101 10 [1,8,0,6,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step150688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150689⟩, True.intro⟩, step150690⟩, True.intro⟩, step150691⟩, step150692⟩, True.intro⟩, step150693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42607 : Forces 13 101 9 [1,8,0,6,0,4,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88274
  decide +kernel

theorem step88275 : Forces 13 101 10 [1,0,8,6,0,4,0,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e622394814a3162882),(1,p 0x19314926990730f18a4122082),(1,p 0x314a2688e730d14a40e1882)] ?_
  decide +kernel

theorem step230005 : Forces 13 101 12 [1,9,8,6,0,4,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step230006 : Forces 13 101 12 [1,9,8,6,11,4,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step323928 : Forces 13 101 13 [1,9,8,6,0,4,11,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323929 : Forces 13 101 13 [1,9,8,6,12,4,11,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step323930 : Forces 13 101 13 [1,9,8,6,0,4,11,12,7,0,3,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step323931 : Forces 13 101 13 [1,9,8,6,0,4,11,0,7,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230007 : Forces 13 101 12 [1,9,8,6,0,4,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step323928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323929⟩, True.intro⟩, True.intro⟩, step323930⟩, True.intro⟩, step323931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230008 : Forces 13 101 12 [1,9,8,6,0,4,0,11,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step230009 : Forces 13 101 12 [1,9,8,6,0,4,0,0,7,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step150694 : Forces 13 101 11 [1,9,8,6,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step230005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230006⟩, True.intro⟩, step230007⟩, step230008⟩, True.intro⟩, step230009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88276 : Forces 13 101 10 [1,9,8,6,0,4,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150694
  decide +kernel

theorem step88277 : Forces 13 101 10 [1,0,8,6,9,4,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step88278 : Forces 13 101 10 [1,0,8,6,0,4,9,0,7,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step150695 : Forces 13 101 11 [1,0,8,6,0,4,0,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step323932 : Forces 13 101 13 [1,10,8,6,0,4,0,9,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323933 : Forces 13 101 13 [1,10,8,6,12,4,0,9,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step323934 : Forces 13 101 13 [1,10,8,6,0,4,12,9,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step323935 : Forces 13 101 13 [1,10,8,6,0,4,0,9,7,12,3,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step230010 : Forces 13 101 12 [1,10,8,6,0,4,0,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step323932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323933⟩, True.intro⟩, step323934⟩, True.intro⟩, True.intro⟩, step323935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150696 : Forces 13 101 11 [1,10,8,6,0,4,0,9,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230010
  decide +kernel

theorem step150697 : Forces 13 101 11 [1,0,8,6,10,4,0,9,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step150698 : Forces 13 101 11 [1,0,8,6,0,4,10,9,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step150699 : Forces 13 101 11 [1,0,8,6,0,4,0,9,7,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step88279 : Forces 13 101 10 [1,0,8,6,0,4,0,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step150695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150696⟩, True.intro⟩, True.intro⟩, step150697⟩, True.intro⟩, step150698⟩, True.intro⟩, True.intro⟩, step150699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88280 : Forces 13 101 10 [1,0,8,6,0,4,0,0,7,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step42608 : Forces 13 101 9 [1,0,8,6,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step88275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88276⟩, True.intro⟩, True.intro⟩, step88277⟩, True.intro⟩, step88278⟩, step88279⟩, True.intro⟩, step88280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88281 : Forces 13 101 10 [1,0,0,6,8,4,0,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step230011 : Forces 13 101 12 [1,9,0,6,8,4,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step230012 : Forces 13 101 12 [1,9,11,6,8,4,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step390842 : Forces 13 101 14 [1,9,0,6,8,4,11,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390843 : Forces 13 101 14 [1,9,13,6,8,4,11,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step390844 : Forces 13 101 14 [1,9,0,6,8,4,11,13,7,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x64c524629034518828c2),(477,p 0xc52818c6)] ?_
  decide +kernel

theorem step390845 : Forces 13 101 14 [1,9,0,6,8,4,11,0,7,13,3,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step323936 : Forces 13 101 13 [1,9,0,6,8,4,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step390842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390844⟩, True.intro⟩, step390845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230013 : Forces 13 101 12 [1,9,0,6,8,4,11,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323936
  decide +kernel

theorem step230014 : Forces 13 101 12 [1,9,0,6,8,4,0,11,7,0,3,2] [] Required := by
  refine collision 3 6 7 9 18 ?_
  decide +kernel

theorem step230015 : Forces 13 101 12 [1,9,0,6,8,4,0,0,7,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step150700 : Forces 13 101 11 [1,9,0,6,8,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step230011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230013⟩, step230014⟩, True.intro⟩, step230015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88282 : Forces 13 101 10 [1,9,0,6,8,4,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150700
  decide +kernel

theorem step88283 : Forces 13 101 10 [1,0,9,6,8,4,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step88284 : Forces 13 101 10 [1,0,0,6,8,4,9,0,7,0,3,2] [] Required := by
  refine priced 5002 [(166,p 0x19314932620e290612828941079a3082),(379,p 0x64c52499283884185922082),(95,p 0x3262924c841c48a1082)] ?_
  decide +kernel

theorem step88285 : Forces 13 101 10 [1,0,0,6,8,4,0,9,7,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step88286 : Forces 13 101 10 [1,0,0,6,8,4,0,0,7,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step42609 : Forces 13 101 9 [1,0,0,6,8,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step88281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88282⟩, step88283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88284⟩, step88285⟩, True.intro⟩, step88286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88287 : Forces 13 101 10 [1,0,0,6,0,4,8,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step230016 : Forces 13 101 12 [1,9,0,6,0,4,8,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step390846 : Forces 13 101 14 [1,9,11,6,0,4,8,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step390847 : Forces 13 101 14 [1,9,11,6,13,4,8,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step390848 : Forces 13 101 14 [1,9,11,6,0,4,8,13,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step390849 : Forces 13 101 14 [1,9,11,6,0,4,8,0,7,13,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step323937 : Forces 13 101 13 [1,9,11,6,0,4,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step390846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390847⟩, True.intro⟩, True.intro⟩, step390848⟩, True.intro⟩, step390849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230017 : Forces 13 101 12 [1,9,11,6,0,4,8,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323937
  decide +kernel

theorem step390850 : Forces 13 101 14 [1,9,0,6,11,4,8,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390851 : Forces 13 101 14 [1,9,13,6,11,4,8,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step390852 : Forces 13 101 14 [1,9,0,6,11,4,8,13,7,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step390853 : Forces 13 101 14 [1,9,0,6,11,4,8,0,7,13,3,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step323938 : Forces 13 101 13 [1,9,0,6,11,4,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step390850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390852⟩, True.intro⟩, step390853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230018 : Forces 13 101 12 [1,9,0,6,11,4,8,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323938
  decide +kernel

theorem step390854 : Forces 13 101 14 [1,9,0,6,0,4,8,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step390855 : Forces 13 101 14 [1,9,13,6,0,4,8,11,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step390856 : Forces 13 101 14 [1,9,0,6,13,4,8,11,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step390857 : Forces 13 101 14 [1,9,0,6,0,4,8,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step323939 : Forces 13 101 13 [1,9,0,6,0,4,8,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step390854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390855⟩, True.intro⟩, step390856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230019 : Forces 13 101 12 [1,9,0,6,0,4,8,11,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323939
  decide +kernel

theorem step390858 : Forces 13 101 14 [1,9,0,6,0,4,8,0,7,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step390859 : Forces 13 101 14 [1,9,13,6,0,4,8,0,7,11,3,2] [] Required := by
  refine collision 0 3 8 12 23 ?_
  decide +kernel

theorem step390860 : Forces 13 101 14 [1,9,0,6,13,4,8,0,7,11,3,2] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step390861 : Forces 13 101 14 [1,9,0,6,0,4,8,13,7,11,3,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step323940 : Forces 13 101 13 [1,9,0,6,0,4,8,0,7,11,3,2] [] Required := by
  refine splitGap ?_ step390858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390859⟩, True.intro⟩, step390860⟩, True.intro⟩, True.intro⟩, step390861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230020 : Forces 13 101 12 [1,9,0,6,0,4,8,0,7,11,3,2] [] Required := by
  refine advance 5 7 ?_ step323940
  decide +kernel

theorem step150701 : Forces 13 101 11 [1,9,0,6,0,4,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step230016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230017⟩, True.intro⟩, step230018⟩, True.intro⟩, True.intro⟩, step230019⟩, True.intro⟩, step230020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88288 : Forces 13 101 10 [1,9,0,6,0,4,8,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150701
  decide +kernel

theorem step88289 : Forces 13 101 10 [1,0,9,6,0,4,8,0,7,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step88290 : Forces 13 101 10 [1,0,0,6,9,4,8,0,7,0,3,2] [] Required := by
  refine priced 5002 [(166,p 0x19314932620e290612828941079a3082),(379,p 0x64c52499283884185922082),(95,p 0x3262924c841c48a1082)] ?_
  decide +kernel

theorem step88291 : Forces 13 101 10 [1,0,0,6,0,4,8,9,7,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step88292 : Forces 13 101 10 [1,0,0,6,0,4,8,0,7,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42610 : Forces 13 101 9 [1,0,0,6,0,4,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step88287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88288⟩, step88289⟩, True.intro⟩, step88290⟩, True.intro⟩, True.intro⟩, step88291⟩, True.intro⟩, step88292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88293 : Forces 13 101 10 [1,0,0,6,0,4,0,8,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step230021 : Forces 13 101 12 [1,9,0,6,0,4,0,8,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323941 : Forces 13 101 13 [1,9,11,6,0,4,0,8,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323942 : Forces 13 101 13 [1,9,11,6,12,4,0,8,7,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step323943 : Forces 13 101 13 [1,9,11,6,0,4,12,8,7,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step323944 : Forces 13 101 13 [1,9,11,6,0,4,0,8,7,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step230022 : Forces 13 101 12 [1,9,11,6,0,4,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step323941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323942⟩, True.intro⟩, step323943⟩, True.intro⟩, True.intro⟩, step323944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230023 : Forces 13 101 12 [1,9,0,6,11,4,0,8,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step230024 : Forces 13 101 12 [1,9,0,6,0,4,11,8,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step230025 : Forces 13 101 12 [1,9,0,6,0,4,0,8,7,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step150702 : Forces 13 101 11 [1,9,0,6,0,4,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step230021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230022⟩, True.intro⟩, step230023⟩, True.intro⟩, step230024⟩, True.intro⟩, True.intro⟩, step230025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88294 : Forces 13 101 10 [1,9,0,6,0,4,0,8,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150702
  decide +kernel

theorem step88295 : Forces 13 101 10 [1,0,9,6,0,4,0,8,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step88296 : Forces 13 101 10 [1,0,0,6,9,4,0,8,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step150703 : Forces 13 101 11 [1,0,0,6,0,4,9,8,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step323945 : Forces 13 101 13 [1,10,0,6,0,4,9,8,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323946 : Forces 13 101 13 [1,10,12,6,0,4,9,8,7,0,3,2] [] Required := by
  refine collision 1 4 5 9 28 ?_
  decide +kernel

theorem step323947 : Forces 13 101 13 [1,10,0,6,12,4,9,8,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step323948 : Forces 13 101 13 [1,10,0,6,0,4,9,8,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230026 : Forces 13 101 12 [1,10,0,6,0,4,9,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step323945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323946⟩, True.intro⟩, step323947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150704 : Forces 13 101 11 [1,10,0,6,0,4,9,8,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230026
  decide +kernel

theorem step150705 : Forces 13 101 11 [1,0,10,6,0,4,9,8,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x326292314822394818a3122082)] ?_
  decide +kernel

theorem step150706 : Forces 13 101 11 [1,0,0,6,10,4,9,8,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c5205962882),(1,p 0x64c5244922082),(1,p 0xc52838e1882)] ?_
  decide +kernel

theorem step150707 : Forces 13 101 11 [1,0,0,6,0,4,9,8,7,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step88297 : Forces 13 101 10 [1,0,0,6,0,4,9,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step150703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150704⟩, step150705⟩, True.intro⟩, step150706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88298 : Forces 13 101 10 [1,0,0,6,0,4,0,8,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step42611 : Forces 13 101 9 [1,0,0,6,0,4,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step88293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88294⟩, step88295⟩, True.intro⟩, step88296⟩, True.intro⟩, step88297⟩, True.intro⟩, True.intro⟩, step88298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42612 : Forces 13 101 9 [1,0,0,6,0,4,0,0,7,8,3,2] [] Required := by
  refine priced 9998 [(833,p 0xca649cc3c72904922082),(1250,p 0x99e39cc34629048e1882)] ?_
  decide +kernel

theorem step19202 : Forces 13 101 8 [1,0,0,6,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step42606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42607⟩, step42608⟩, True.intro⟩, step42609⟩, True.intro⟩, step42610⟩, step42611⟩, True.intro⟩, step42612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42613 : Forces 13 101 9 [1,0,0,6,0,4,0,0,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step230027 : Forces 13 101 12 [1,8,0,6,0,4,0,0,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step230028 : Forces 13 101 12 [1,8,11,6,0,4,0,0,0,7,3,2] [] Required := by
  refine priced 5 [(1,p 0x194d120e61a3148),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step230029 : Forces 13 101 12 [1,8,0,6,11,4,0,0,0,7,3,2] [] Required := by
  refine priced 2 [(1,p 0x1344739c20c6),(1,p 0x9a239ce)] ?_
  decide +kernel

theorem step230030 : Forces 13 101 12 [1,8,0,6,0,4,11,0,0,7,3,2] [] Required := by
  refine priced 1 [(1,p 0x990840529418c6)] ?_
  decide +kernel

theorem step390862 : Forces 13 101 14 [1,8,0,6,0,4,0,11,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step390863 : Forces 13 101 14 [1,8,13,6,0,4,0,11,0,7,3,2] [] Required := by
  refine priced 5 [(1,p 0xc92941120e61a3148)] ?_
  decide +kernel

theorem step426357 : Forces 13 101 15 [1,8,0,6,13,4,0,11,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step426358 : Forces 13 101 15 [1,8,14,6,13,4,0,11,0,7,3,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step442293 : Forces 13 101 16 [1,8,0,6,13,4,14,11,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442294 : Forces 13 101 16 [1,8,15,6,13,4,14,11,0,7,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step442295 : Forces 13 101 16 [1,8,0,6,13,4,14,11,15,7,3,2] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step426359 : Forces 13 101 15 [1,8,0,6,13,4,14,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step442293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442296 : Forces 13 101 16 [1,8,0,6,13,4,0,11,14,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step442297 : Forces 13 101 16 [1,8,15,6,13,4,0,11,14,7,3,2] [] Required := by
  refine collision 0 3 8 11 24 ?_
  decide +kernel

theorem step442298 : Forces 13 101 16 [1,8,0,6,13,4,15,11,14,7,3,2] [] Required := by
  refine collision 6 8 8 12 26 ?_
  decide +kernel

theorem step426360 : Forces 13 101 15 [1,8,0,6,13,4,0,11,14,7,3,2] [] Required := by
  refine splitGap ?_ step442296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390864 : Forces 13 101 14 [1,8,0,6,13,4,0,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step426357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426359⟩, True.intro⟩, step426360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426361 : Forces 13 101 15 [1,8,0,6,0,4,13,11,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step426362 : Forces 13 101 15 [1,8,14,6,0,4,13,11,0,7,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step426363 : Forces 13 101 15 [1,8,0,6,14,4,13,11,0,7,3,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step426364 : Forces 13 101 15 [1,8,0,6,0,4,13,11,14,7,3,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step390865 : Forces 13 101 14 [1,8,0,6,0,4,13,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step426361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426362⟩, True.intro⟩, step426363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426365 : Forces 13 101 15 [1,8,0,6,0,4,0,11,13,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step426366 : Forces 13 101 15 [1,8,14,6,0,4,0,11,13,7,3,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step426367 : Forces 13 101 15 [1,8,0,6,14,4,0,11,13,7,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step426368 : Forces 13 101 15 [1,8,0,6,0,4,14,11,13,7,3,2] [] Required := by
  refine collision 6 8 8 12 25 ?_
  decide +kernel

theorem step390866 : Forces 13 101 14 [1,8,0,6,0,4,0,11,13,7,3,2] [] Required := by
  refine splitGap ?_ step426365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426366⟩, True.intro⟩, step426367⟩, True.intro⟩, step426368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323949 : Forces 13 101 13 [1,8,0,6,0,4,0,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step390862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390863⟩, True.intro⟩, step390864⟩, True.intro⟩, step390865⟩, True.intro⟩, step390866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230031 : Forces 13 101 12 [1,8,0,6,0,4,0,11,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step323949
  decide +kernel

theorem step230032 : Forces 13 101 12 [1,8,0,6,0,4,0,0,11,7,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x4d11ce61a314824418820c2),(3333,p 0x44739c294a),(1667,p 0x2239ce)] ?_
  decide +kernel

theorem step150708 : Forces 13 101 11 [1,8,0,6,0,4,0,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step230027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230028⟩, True.intro⟩, step230029⟩, True.intro⟩, step230030⟩, step230031⟩, step230032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88299 : Forces 13 101 10 [1,8,0,6,0,4,0,0,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step150708
  decide +kernel

theorem step42614 : Forces 13 101 9 [1,8,0,6,0,4,0,0,0,7,3,2] [] Required := by
  refine advance 0 2 ?_ step88299
  decide +kernel

theorem step88300 : Forces 13 101 10 [1,0,8,6,0,4,0,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e622394814a3162882),(1,p 0xca6990730f18a4122082),(1,p 0x9a688e730d14a40e1882)] ?_
  decide +kernel

theorem step88301 : Forces 13 101 10 [1,9,8,6,0,4,0,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step88302 : Forces 13 101 10 [1,0,8,6,9,4,0,0,0,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x6594c939841ca1ce4162882),(1,p 0x329a641cc1ce5122082),(1,p 0x134d11ce60e1882)] ?_
  decide +kernel

theorem step88303 : Forces 13 101 10 [1,0,8,6,0,4,9,0,0,7,3,2] [] Required := by
  refine priced 10 [(1,p 0xcae4a0e21061e394818a3122082),(2,p 0x26421014a50a1082),(1,p 0x4210)] ?_
  decide +kernel

theorem step230033 : Forces 13 101 12 [1,0,8,6,0,4,0,9,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step230034 : Forces 13 101 12 [1,11,8,6,0,4,0,9,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step230035 : Forces 13 101 12 [1,0,8,6,11,4,0,9,0,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step390867 : Forces 13 101 14 [1,0,8,6,0,4,11,9,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step390868 : Forces 13 101 14 [1,13,8,6,0,4,11,9,0,7,3,2] [] Required := by
  refine collision 0 2 2 4 14 ?_
  decide +kernel

theorem step390869 : Forces 13 101 14 [1,0,8,6,13,4,11,9,0,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step390870 : Forces 13 101 14 [1,0,8,6,0,4,11,9,13,7,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step323950 : Forces 13 101 13 [1,0,8,6,0,4,11,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step390867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step390868⟩, True.intro⟩, True.intro⟩, step390869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230036 : Forces 13 101 12 [1,0,8,6,0,4,11,9,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step323950
  decide +kernel

theorem step230037 : Forces 13 101 12 [1,0,8,6,0,4,0,9,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step150709 : Forces 13 101 11 [1,0,8,6,0,4,0,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step230033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230034⟩, True.intro⟩, True.intro⟩, step230035⟩, True.intro⟩, step230036⟩, True.intro⟩, step230037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88304 : Forces 13 101 10 [1,0,8,6,0,4,0,9,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step150709
  decide +kernel

theorem step88305 : Forces 13 101 10 [1,0,8,6,0,4,0,0,9,7,3,2] [] Required := by
  refine priced 10000 [(417,p 0x65524e61e394818a3122082),(416,p 0x55120e61e314818a3122082),(1250,p 0x2688e730d14a40e1882)] ?_
  decide +kernel

theorem step42615 : Forces 13 101 9 [1,0,8,6,0,4,0,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step88300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88301⟩, True.intro⟩, True.intro⟩, step88302⟩, True.intro⟩, step88303⟩, step88304⟩, step88305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42616 : Forces 13 101 9 [1,0,0,6,8,4,0,0,0,7,3,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step42617 : Forces 13 101 9 [1,0,0,6,0,4,8,0,0,7,3,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step88306 : Forces 13 101 10 [1,0,0,6,0,4,0,8,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step88307 : Forces 13 101 10 [1,9,0,6,0,4,0,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step230038 : Forces 13 101 12 [1,0,9,6,0,4,0,8,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step230039 : Forces 13 101 12 [1,11,9,6,0,4,0,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step230040 : Forces 13 101 12 [1,0,9,6,11,4,0,8,0,7,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step230041 : Forces 13 101 12 [1,0,9,6,0,4,11,8,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step230042 : Forces 13 101 12 [1,0,9,6,0,4,0,8,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step150710 : Forces 13 101 11 [1,0,9,6,0,4,0,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step230038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230039⟩, True.intro⟩, True.intro⟩, step230040⟩, True.intro⟩, step230041⟩, True.intro⟩, step230042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88308 : Forces 13 101 10 [1,0,9,6,0,4,0,8,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step150710
  decide +kernel

theorem step88309 : Forces 13 101 10 [1,0,0,6,9,4,0,8,0,7,3,2] [] Required := by
  refine priced 20 [(1,p 0xc98941320e61072883906962882),(1,p 0xc98941320e61072873906922082),(2,p 0x12948739c38a1082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step230043 : Forces 13 101 12 [1,0,0,6,0,4,9,8,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step230044 : Forces 13 101 12 [1,11,0,6,0,4,9,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step230045 : Forces 13 101 12 [1,0,11,6,0,4,9,8,0,7,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step230046 : Forces 13 101 12 [1,0,0,6,11,4,9,8,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step230047 : Forces 13 101 12 [1,0,0,6,0,4,9,8,11,7,3,2] [] Required := by
  refine collision 5 8 8 11 21 ?_
  decide +kernel

theorem step150711 : Forces 13 101 11 [1,0,0,6,0,4,9,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step230043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230044⟩, step230045⟩, True.intro⟩, step230046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88310 : Forces 13 101 10 [1,0,0,6,0,4,9,8,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step150711
  decide +kernel

theorem step88311 : Forces 13 101 10 [1,0,0,6,0,4,0,8,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step42618 : Forces 13 101 9 [1,0,0,6,0,4,0,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step88306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88307⟩, step88308⟩, True.intro⟩, step88309⟩, True.intro⟩, step88310⟩, True.intro⟩, step88311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42619 : Forces 13 101 9 [1,0,0,6,0,4,0,0,8,7,3,2] [] Required := by
  refine priced 9998 [(833,p 0xca649cc3c72904922082),(1250,p 0x99e39cc34629048e1882)] ?_
  decide +kernel

theorem step19203 : Forces 13 101 8 [1,0,0,6,0,4,0,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step42613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42614⟩, step42615⟩, True.intro⟩, step42616⟩, True.intro⟩, step42617⟩, step42618⟩, step42619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19204 : Forces 13 101 8 [1,0,0,0,6,4,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc20e51e5962882),(1,p 0xcb29a641cc1ce51a4922082),(1,p 0x6534d11ce61638e1882)] ?_
  decide +kernel

end Pure13L101
