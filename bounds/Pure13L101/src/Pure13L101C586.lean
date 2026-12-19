import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29721 : Forces 13 101 9 [1,0,0,3,0,7,0,5,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step117022 : Forces 13 101 11 [1,8,0,3,0,7,0,5,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117023 : Forces 13 101 11 [1,8,10,3,0,7,0,5,0,0,2,4] [] Required := by
  refine priced 10000 [(588,p 0x1964c4a0992730f1ca40c51852882942),(588,p 0x32b92941320e61a3148),(589,p 0x32992941120e61a2948)] ?_
  decide +kernel

theorem step117024 : Forces 13 101 11 [1,8,0,3,10,7,0,5,0,0,2,4] [] Required := by
  refine priced 10000 [(333,p 0x1964c4a0b92730839441c834518828c2),(667,p 0x1964c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step186695 : Forces 13 101 12 [1,8,0,3,0,7,10,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186696 : Forces 13 101 12 [1,8,11,3,0,7,10,5,0,0,2,4] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step186697 : Forces 13 101 12 [1,8,0,3,11,7,10,5,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step275105 : Forces 13 101 13 [1,8,0,3,0,7,10,5,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275106 : Forces 13 101 13 [1,8,12,3,0,7,10,5,11,0,2,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step275107 : Forces 13 101 13 [1,8,0,3,12,7,10,5,11,0,2,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step275108 : Forces 13 101 13 [1,8,0,3,0,7,10,5,11,12,2,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step186698 : Forces 13 101 12 [1,8,0,3,0,7,10,5,11,0,2,4] [] Required := by
  refine splitGap ?_ step275105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275106⟩, True.intro⟩, step275107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186699 : Forces 13 101 12 [1,8,0,3,0,7,10,5,0,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step117025 : Forces 13 101 11 [1,8,0,3,0,7,10,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step186695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186696⟩, True.intro⟩, step186697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186698⟩, step186699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186700 : Forces 13 101 12 [1,8,0,3,0,7,0,5,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186701 : Forces 13 101 12 [1,8,11,3,0,7,0,5,10,0,2,4] [] Required := by
  refine priced 5 [(1,p 0x192d492641cc3462902946)] ?_
  decide +kernel

theorem step186702 : Forces 13 101 12 [1,8,0,3,11,7,0,5,10,0,2,4] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520b92730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step275109 : Forces 13 101 13 [1,8,0,3,0,7,11,5,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275110 : Forces 13 101 13 [1,8,12,3,0,7,11,5,10,0,2,4] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step275111 : Forces 13 101 13 [1,8,0,3,12,7,11,5,10,0,2,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step275112 : Forces 13 101 13 [1,8,0,3,0,7,11,5,10,12,2,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step186703 : Forces 13 101 12 [1,8,0,3,0,7,11,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step275109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275110⟩, True.intro⟩, step275111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186704 : Forces 13 101 12 [1,8,0,3,0,7,0,5,10,11,2,4] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step117026 : Forces 13 101 11 [1,8,0,3,0,7,0,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step186700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186701⟩, True.intro⟩, step186702⟩, True.intro⟩, step186703⟩, True.intro⟩, True.intro⟩, step186704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186705 : Forces 13 101 12 [1,8,0,3,0,7,0,5,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186706 : Forces 13 101 12 [1,8,11,3,0,7,0,5,0,10,2,4] [] Required := by
  refine priced 9999 [(588,p 0x1931282641cc3462902946),(2353,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step186707 : Forces 13 101 12 [1,8,0,3,11,7,0,5,0,10,2,4] [] Required := by
  refine priced 10000 [(333,p 0x64c4a0b92730839441c834518828c2),(667,p 0x64c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step186708 : Forces 13 101 12 [1,8,0,3,0,7,11,5,0,10,2,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step186709 : Forces 13 101 12 [1,8,0,3,0,7,0,5,11,10,2,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step117027 : Forces 13 101 11 [1,8,0,3,0,7,0,5,0,10,2,4] [] Required := by
  refine splitGap ?_ step186705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186706⟩, True.intro⟩, step186707⟩, True.intro⟩, step186708⟩, True.intro⟩, step186709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63292 : Forces 13 101 10 [1,8,0,3,0,7,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step117022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117023⟩, True.intro⟩, step117024⟩, True.intro⟩, step117025⟩, True.intro⟩, step117026⟩, step117027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29722 : Forces 13 101 9 [1,8,0,3,0,7,0,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63292
  decide +kernel

theorem step29723 : Forces 13 101 9 [1,0,8,3,0,7,0,5,0,0,2,4] [] Required := by
  refine priced 50 [(1,p 0x32c98941324e622394818a3162882),(2,p 0x32c98941324e622394818a3122082),(1,p 0x32c98941324e61e314818a3122082),(2,p 0x32a92941120e61a294814a3122082),(2,p 0x194c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step29724 : Forces 13 101 9 [1,0,0,3,8,7,0,5,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step63293 : Forces 13 101 10 [1,0,0,3,0,7,8,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step186710 : Forces 13 101 12 [1,9,0,3,0,7,8,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186711 : Forces 13 101 12 [1,9,11,3,0,7,8,5,0,0,2,4] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step186712 : Forces 13 101 12 [1,9,0,3,11,7,8,5,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step186713 : Forces 13 101 12 [1,9,0,3,0,7,8,5,11,0,2,4] [] Required := by
  refine priced 9997 [(833,p 0x64c5246290314722414834518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step186714 : Forces 13 101 12 [1,9,0,3,0,7,8,5,0,11,2,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step117028 : Forces 13 101 11 [1,9,0,3,0,7,8,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step186710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186711⟩, True.intro⟩, step186712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186713⟩, step186714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63294 : Forces 13 101 10 [1,9,0,3,0,7,8,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117028
  decide +kernel

theorem step63295 : Forces 13 101 10 [1,0,9,3,0,7,8,5,0,0,2,4] [] Required := by
  refine priced 9999 [(625,p 0x1964c4a05a4e252622414818a3162882),(208,p 0x655252812938d14a4122082),(417,p 0x32a92940d14a4122082),(208,p 0x32992940d14a4122082)] ?_
  decide +kernel

theorem step63296 : Forces 13 101 10 [1,0,0,3,9,7,8,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step63297 : Forces 13 101 10 [1,0,0,3,0,7,8,5,9,0,2,4] [] Required := by
  refine priced 10001 [(471,p 0xc98a48c5205a8e4482906962882),(117,p 0x64c5245a903c72905962082),(118,p 0x3262923c72905922082),(235,p 0x3262923c62904922082),(353,p 0x325a923462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step63298 : Forces 13 101 10 [1,0,0,3,0,7,8,5,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step29725 : Forces 13 101 9 [1,0,0,3,0,7,8,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63294⟩, step63295⟩, True.intro⟩, step63296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63297⟩, step63298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29726 : Forces 13 101 9 [1,0,0,3,0,7,0,5,8,0,2,4] [] Required := by
  refine priced 33 [(1,p 0x32629231482649cc4472906962882),(1,p 0x3262922d482649cc3c72906922082),(2,p 0x3262922d482649cc3c72905922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step63299 : Forces 13 101 10 [1,0,0,3,0,7,0,5,0,8,2,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step63300 : Forces 13 101 10 [1,9,0,3,0,7,0,5,0,8,2,4] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step63301 : Forces 13 101 10 [1,0,9,3,0,7,0,5,0,8,2,4] [] Required := by
  refine priced 10003 [(556,p 0xc96941320e61e394818a3122082),(1111,p 0xc92941120e61a314814a3122082),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step63302 : Forces 13 101 10 [1,0,0,3,9,7,0,5,0,8,2,4] [] Required := by
  refine priced 10000 [(270,p 0xc98941724e610728839079a3082),(135,p 0xc98941724e61072883906962882),(271,p 0xc98941324e61072883906962882),(270,p 0xc98941320e61072873905962882)] ?_
  decide +kernel

theorem step63303 : Forces 13 101 10 [1,0,0,3,0,7,9,5,0,8,2,4] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step63304 : Forces 13 101 10 [1,0,0,3,0,7,0,5,9,8,2,4] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step29727 : Forces 13 101 9 [1,0,0,3,0,7,0,5,0,8,2,4] [] Required := by
  refine splitGap ?_ step63299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63300⟩, step63301⟩, True.intro⟩, step63302⟩, True.intro⟩, step63303⟩, True.intro⟩, step63304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13681 : Forces 13 101 8 [1,0,0,3,0,7,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step29721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29722⟩, step29723⟩, True.intro⟩, step29724⟩, True.intro⟩, step29725⟩, True.intro⟩, step29726⟩, step29727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29728 : Forces 13 101 9 [1,0,0,3,0,0,7,5,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step117029 : Forces 13 101 11 [1,8,0,3,0,0,7,5,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step117030 : Forces 13 101 11 [1,8,10,3,0,0,7,5,0,0,2,4] [] Required := by
  refine priced 50 [(1,p 0x1964c4a05a4e4cf1ca40a51852882942),(2,p 0x65725281293913452902946),(7,p 0x65325281293913452902946),(2,p 0x32992940949c8962948),(1,p 0x5c94a4294a)] ?_
  decide +kernel

theorem step117031 : Forces 13 101 11 [1,8,0,3,10,0,7,5,0,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e448314418834518828c2),(1,p 0x1964c4a04a4e448314418834518828c2)] ?_
  decide +kernel

theorem step186715 : Forces 13 101 12 [1,8,0,3,0,10,7,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186716 : Forces 13 101 12 [1,8,11,3,0,10,7,5,0,0,2,4] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step186717 : Forces 13 101 12 [1,8,0,3,11,10,7,5,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step186718 : Forces 13 101 12 [1,8,0,3,0,10,7,5,11,0,2,4] [] Required := by
  refine priced 9997 [(833,p 0x64c5246290314722414834518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step186719 : Forces 13 101 12 [1,8,0,3,0,10,7,5,0,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step117032 : Forces 13 101 11 [1,8,0,3,0,10,7,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step186715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186716⟩, True.intro⟩, step186717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186718⟩, step186719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117033 : Forces 13 101 11 [1,8,0,3,0,0,7,5,10,0,2,4] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c9a2414834518828c2),(834,p 0x631818c6)] ?_
  decide +kernel

theorem step117034 : Forces 13 101 11 [1,8,0,3,0,0,7,5,0,10,2,4] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step63305 : Forces 13 101 10 [1,8,0,3,0,0,7,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step117029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117030⟩, True.intro⟩, step117031⟩, step117032⟩, True.intro⟩, True.intro⟩, step117033⟩, step117034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29729 : Forces 13 101 9 [1,8,0,3,0,0,7,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63305
  decide +kernel

theorem step29730 : Forces 13 101 9 [1,0,8,3,0,0,7,5,0,0,2,4] [] Required := by
  refine priced 10003 [(667,p 0x32c98940c49c9a241481ca3162882),(666,p 0xca64a5044b14a4122082)] ?_
  decide +kernel

theorem step29731 : Forces 13 101 9 [1,0,0,3,8,0,7,5,0,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x32c98940b49c89062883107962882)] ?_
  decide +kernel

theorem step63306 : Forces 13 101 10 [1,0,0,3,0,8,7,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step186720 : Forces 13 101 12 [1,9,0,3,0,8,7,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186721 : Forces 13 101 12 [1,9,11,3,0,8,7,5,0,0,2,4] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step186722 : Forces 13 101 12 [1,9,0,3,11,8,7,5,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step186723 : Forces 13 101 12 [1,9,0,3,0,8,7,5,11,0,2,4] [] Required := by
  refine priced 9997 [(833,p 0x64c5246290314722414834518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step409899 : Forces 13 101 15 [1,9,0,3,0,8,7,5,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409900 : Forces 13 101 15 [1,9,14,3,0,8,7,5,0,11,2,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step409901 : Forces 13 101 15 [1,9,0,3,14,8,7,5,0,11,2,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step409902 : Forces 13 101 15 [1,9,0,3,0,8,7,5,14,11,2,4] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step361038 : Forces 13 101 14 [1,9,0,3,0,8,7,5,0,11,2,4] [] Required := by
  refine splitGap ?_ step409899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409900⟩, True.intro⟩, step409901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275113 : Forces 13 101 13 [1,9,0,3,0,8,7,5,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361038
  decide +kernel

theorem step186724 : Forces 13 101 12 [1,9,0,3,0,8,7,5,0,11,2,4] [] Required := by
  refine advance 6 8 ?_ step275113
  decide +kernel

theorem step117035 : Forces 13 101 11 [1,9,0,3,0,8,7,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step186720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186721⟩, True.intro⟩, step186722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186723⟩, step186724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63307 : Forces 13 101 10 [1,9,0,3,0,8,7,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117035
  decide +kernel

theorem step63308 : Forces 13 101 10 [1,0,9,3,0,8,7,5,0,0,2,4] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step63309 : Forces 13 101 10 [1,0,0,3,9,8,7,5,0,0,2,4] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step63310 : Forces 13 101 10 [1,0,0,3,0,8,7,5,9,0,2,4] [] Required := by
  refine priced 10001 [(471,p 0xc98a48c5205a8e4482906962882),(117,p 0x64c5245a903c72905962082),(118,p 0x3262923c72905922082),(235,p 0x3262923c62904922082),(353,p 0x325a923462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step63311 : Forces 13 101 10 [1,0,0,3,0,8,7,5,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step29732 : Forces 13 101 9 [1,0,0,3,0,8,7,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63307⟩, step63308⟩, True.intro⟩, step63309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63310⟩, step63311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29733 : Forces 13 101 9 [1,0,0,3,0,0,7,5,8,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a3934482906962882),(834,p 0x631848a1082)] ?_
  decide +kernel

theorem step29734 : Forces 13 101 9 [1,0,0,3,0,0,7,5,0,8,2,4] [] Required := by
  refine priced 9998 [(714,p 0x1931281893934482906962882),(357,p 0x12948f2c529048a1082),(358,p 0x4a523c529448a1082),(357,p 0x3c529448a1082),(357,p 0x48a1082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step13682 : Forces 13 101 8 [1,0,0,3,0,0,7,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step29728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29729⟩, step29730⟩, True.intro⟩, step29731⟩, step29732⟩, True.intro⟩, True.intro⟩, step29733⟩, step29734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13683 : Forces 13 101 8 [1,0,0,3,0,0,0,5,7,0,2,4] [] Required := by
  refine priced 10000 [(889,p 0x64c52462904d34472905962882),(222,p 0x64c52462904d33462905922082),(222,p 0x3c631848a1082),(445,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step29735 : Forces 13 101 9 [1,0,0,3,0,0,0,5,0,7,2,4] [8] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step29736 : Forces 13 101 9 [1,8,0,3,0,0,0,5,0,7,2,4] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step29737 : Forces 13 101 9 [1,0,8,3,0,0,0,5,0,7,2,4] [] Required := by
  refine priced 10000 [(417,p 0x1931282689e394818a3122082),(416,p 0x192d282689e394818a3122082),(417,p 0x192d282289a314814a3122082),(1250,p 0x44d14a50a1082)] ?_
  decide +kernel

theorem step29738 : Forces 13 101 9 [1,0,0,3,8,0,0,5,0,7,2,4] [] Required := by
  refine priced 10003 [(526,p 0x1931282699062883106962882),(527,p 0x1931282689062873105962882)] ?_
  decide +kernel

theorem step117036 : Forces 13 101 11 [1,0,0,3,0,8,0,5,0,7,2,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step275114 : Forces 13 101 13 [1,10,0,3,0,8,0,5,0,7,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step275115 : Forces 13 101 13 [1,10,12,3,0,8,0,5,0,7,2,4] [] Required := by
  refine priced 10001 [(1667,p 0xb94941120e61a3148),(833,p 0x992941120e61a3148)] ?_
  decide +kernel

theorem step275116 : Forces 13 101 13 [1,10,0,3,12,8,0,5,0,7,2,4] [] Required := by
  refine priced 10002 [(208,p 0x64c4a0b92730839441c834518828c2),(625,p 0x64c4a0990730839441c834518828c2),(209,p 0x64c4a0990730839441c834418820c2)] ?_
  decide +kernel

theorem step409903 : Forces 13 101 15 [1,10,0,3,0,8,12,5,0,7,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409904 : Forces 13 101 15 [1,10,14,3,0,8,12,5,0,7,2,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step409905 : Forces 13 101 15 [1,10,0,3,14,8,12,5,0,7,2,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step409906 : Forces 13 101 15 [1,10,0,3,0,8,12,5,14,7,2,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step361039 : Forces 13 101 14 [1,10,0,3,0,8,12,5,0,7,2,4] [] Required := by
  refine splitGap ?_ step409903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409904⟩, True.intro⟩, step409905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275117 : Forces 13 101 13 [1,10,0,3,0,8,12,5,0,7,2,4] [] Required := by
  refine advance 9 12 ?_ step361039
  decide +kernel

theorem step275118 : Forces 13 101 13 [1,10,0,3,0,8,0,5,12,7,2,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186725 : Forces 13 101 12 [1,10,0,3,0,8,0,5,0,7,2,4] [] Required := by
  refine splitGap ?_ step275114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275115⟩, True.intro⟩, step275116⟩, True.intro⟩, step275117⟩, True.intro⟩, step275118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117037 : Forces 13 101 11 [1,10,0,3,0,8,0,5,0,7,2,4] [] Required := by
  refine advance 0 2 ?_ step186725
  decide +kernel

theorem step117038 : Forces 13 101 11 [1,0,10,3,0,8,0,5,0,7,2,4] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step117039 : Forces 13 101 11 [1,0,0,3,10,8,0,5,0,7,2,4] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step117040 : Forces 13 101 11 [1,0,0,3,0,8,10,5,0,7,2,4] [] Required := by
  refine priced 9998 [(833,p 0xc98940b49c4a4c4482906962882),(834,p 0x48a1082)] ?_
  decide +kernel

theorem step117041 : Forces 13 101 11 [1,0,0,3,0,8,0,5,10,7,2,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step63312 : Forces 13 101 10 [1,0,0,3,0,8,0,5,0,7,2,4] [] Required := by
  refine splitGap ?_ step117036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117037⟩, step117038⟩, True.intro⟩, step117039⟩, True.intro⟩, step117040⟩, True.intro⟩, step117041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29739 : Forces 13 101 9 [1,0,0,3,0,8,0,5,0,7,2,4] [] Required := by
  refine advance 9 11 ?_ step63312
  decide +kernel

theorem step29740 : Forces 13 101 9 [1,0,0,3,0,0,8,5,0,7,2,4] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step29741 : Forces 13 101 9 [1,0,0,3,0,0,0,5,8,7,2,4] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step13684 : Forces 13 101 8 [1,0,0,3,0,0,0,5,0,7,2,4] [] Required := by
  refine splitGap ?_ step29735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29736⟩, step29737⟩, True.intro⟩, step29738⟩, step29739⟩, step29740⟩, True.intro⟩, step29741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2566 : Forces 13 101 6 [1,0,0,3,0,0,0,0,5,0,2,4] [] Required := by
  refine priced 16 [(1,p 0xc98a4974d33c72905962882),(1,p 0xc98a4974d33c72905922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step2567 : Forces 13 101 6 [1,0,0,3,0,0,0,0,0,5,2,4] [] Required := by
  refine priced 16 [(1,p 0x6595513c72905922082),(1,p 0x6554513c72905922082),(2,p 0x44f34529438a1082)] ?_
  decide +kernel

theorem step848 : Forces 13 101 5 [1,0,0,0,3,0,0,0,0,0,2,0] [4] Required := by
  refine priced 18 [(1,p 0xc98c5996594d320c51e5962882),(1,p 0xc98c5996534d11cc51a4922082),(1,p 0xc98c5994d344f18c51638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step6491 : Forces 13 101 7 [1,4,0,0,3,0,0,0,0,0,2,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca6990628f2c518828c2),(1,p 0x64c62ccb29a688e628d24418820c2),(1,p 0x64c62cca69a278c628b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step6492 : Forces 13 101 7 [1,4,6,0,3,0,0,0,0,0,2,0] [] Required := by
  refine priced 10001 [(156,p 0x3263166595d34c831478c41862083102),(469,p 0x3263166595d344831468a41852082902),(469,p 0x3263166574d344731458a41852082902),(1328,p 0x64c62cba689e318c),(1172,p 0x19318b2689e318c)] ?_
  decide +kernel

theorem step6493 : Forces 13 101 7 [1,4,0,6,3,0,0,0,0,0,2,0] [] Required := by
  refine priced 10002 [(851,p 0x3263166596534c831439882c518828c2),(71,p 0x3263166594d344831439882c518828c2),(142,p 0x3263166594d144831439882c518828c2),(71,p 0x3263166594d1447314318824418820c2),(71,p 0x326316314a2279e318a)] ?_
  decide +kernel

theorem step6494 : Forces 13 101 7 [1,4,0,0,3,6,0,0,0,0,2,0] [] Required := by
  refine priced 10000 [(357,p 0x32631665965724e612728f34618830c2),(238,p 0x32631665965324e610728f34618830c2),(595,p 0x3263166574d120e60e728d1c318818c2),(120,p 0x19318b32aa688e730b1c318818c2),(238,p 0x64c62cba688e73891c318818c2)] ?_
  decide +kernel

theorem step6495 : Forces 13 101 7 [1,4,0,0,3,0,6,0,0,0,2,0] [] Required := by
  refine priced 10000 [(294,p 0x32631665964a41c992628f34518828c2),(294,p 0x3263166595c941c890628f2c518828c2),(294,p 0x3263166595c941c890628d2c518828c2),(589,p 0x3263166554c841c78e628b1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step6496 : Forces 13 101 7 [1,4,0,0,3,0,0,6,0,0,2,0] [] Required := by
  refine priced 10000 [(833,p 0x326316659312826990628f2c518828c2),(834,p 0x32631665325282278c628b1c318818c2),(3333,p 0x6318)] ?_
  decide +kernel

theorem step6497 : Forces 13 101 7 [1,4,0,0,3,0,0,0,6,0,2,0] [] Required := by
  refine priced 10001 [(476,p 0x32631664c524ba6990628f2c518828c2),(476,p 0x32631664c524ba6990628d2c518828c2),(477,p 0x32631664b5249a278e628b1c318818c2)] ?_
  decide +kernel

theorem step6498 : Forces 13 101 7 [1,4,0,0,3,0,0,0,0,6,2,0] [] Required := by
  refine priced 10000 [(154,p 0x326316318a32cae990628f2c518828c2),(154,p 0x326316318a32cae890628f2c518828c2),(154,p 0x326316318a32caa890628f2c518828c2),(153,p 0x326316318a32ba688e628d2c518828c2),(1231,p 0x326316318a2e8a278c628b1c318818c2),(769,p 0x19318b18c5113cd18c51618c6)] ?_
  decide +kernel

theorem step13685 : Forces 13 101 8 [1,4,0,0,3,0,0,0,0,0,2,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step13686 : Forces 13 101 8 [1,4,7,0,3,0,0,0,0,0,2,6] [] Required := by
  refine priced 9998 [(833,p 0x6594d344731468a41852082902),(2500,p 0x5d344f3463142108),(2500,p 0x9a239ce)] ?_
  decide +kernel

theorem step13687 : Forces 13 101 8 [1,4,0,7,3,0,0,0,0,0,2,6] [] Required := by
  refine priced 10000 [(139,p 0x6596534c831439882c518828c2),(694,p 0x6595d34c831439882c518828c2),(278,p 0x6595d344731439882c518828c2),(139,p 0xba689e318c),(278,p 0xb52889e318c),(139,p 0x294a1e318c)] ?_
  decide +kernel

theorem step63313 : Forces 13 101 10 [1,4,0,0,3,7,0,0,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step63314 : Forces 13 101 10 [1,4,9,0,3,7,0,0,0,0,2,6] [] Required := by
  refine priced 9998 [(769,p 0x32cae990730839478c41862083102),(3846,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step63315 : Forces 13 101 10 [1,4,0,9,3,7,0,0,0,0,2,6] [] Required := by
  refine priced 40 [(3,p 0x32cb2992730839441c834618830c2),(1,p 0x195d344739839ca24318818c2),(3,p 0xba689e39cc),(1,p 0xba64210)] ?_
  decide +kernel

theorem step63316 : Forces 13 101 10 [1,4,0,0,3,7,9,0,0,0,2,6] [] Required := by
  refine priced 9998 [(95,p 0x32cb25a0e25061282913c618830c2),(429,p 0x32cb2520e250612828f34618830c2),(47,p 0x32cae4a0e210610828f34518828c2),(381,p 0xcb2990838d1c318818c2),(667,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step186726 : Forces 13 101 12 [1,4,0,0,3,7,0,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step186727 : Forces 13 101 12 [1,4,11,0,3,7,0,9,0,0,2,6] [] Required := by
  refine priced 9998 [(588,p 0x1964c4a0992730839478c41862083102),(2353,p 0xb92948739c2108)] ?_
  decide +kernel

theorem step186728 : Forces 13 101 12 [1,4,0,11,3,7,0,9,0,0,2,6] [] Required := by
  refine priced 9999 [(556,p 0x1964c4a0a92730939441c834618830c2),(277,p 0x1964b4a0990730839439c834618830c2),(1111,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step186729 : Forces 13 101 12 [1,4,0,0,3,7,11,9,0,0,2,6] [] Required := by
  refine priced 10002 [(513,p 0x1964c4a05a4e252612929134618830c2),(256,p 0x32b92940d1c318818c2),(1026,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step186730 : Forces 13 101 12 [1,4,0,0,3,7,0,9,11,0,2,6] [] Required := by
  refine priced 10003 [(667,p 0x19314918a41524e612728f34618830c2),(666,p 0xc96a4911ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step186731 : Forces 13 101 12 [1,4,0,0,3,7,0,9,0,11,2,6] [] Required := by
  refine priced 10003 [(417,p 0xc98941324e610728f34618830c2),(1250,p 0xb9294111ce60e728d1c318818c2),(416,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step117042 : Forces 13 101 11 [1,4,0,0,3,7,0,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step186726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186727⟩, step186728⟩, True.intro⟩, True.intro⟩, step186729⟩, True.intro⟩, step186730⟩, step186731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63317 : Forces 13 101 10 [1,4,0,0,3,7,0,9,0,0,2,6] [] Required := by
  refine advance 4 6 ?_ step117042
  decide +kernel

theorem step63318 : Forces 13 101 10 [1,4,0,0,3,7,0,0,9,0,2,6] [] Required := by
  refine priced 10003 [(533,p 0x32629265724e612728f34618830c2),(134,p 0x32629265324e610728f34618830c2),(266,p 0x325a924d11ce60e728b1c318818c2),(134,p 0x3252924d11ce60e728b1c318818c2),(266,p 0x3252924cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step63319 : Forces 13 101 10 [1,4,0,0,3,7,0,0,0,9,2,6] [] Required := by
  refine priced 10001 [(1667,p 0x174d11ce60e728d1c318818c2),(1666,p 0x2688e738b1c318818c2),(1667,p 0x1344739c2108)] ?_
  decide +kernel

theorem step29742 : Forces 13 101 9 [1,4,0,0,3,7,0,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step63313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63314⟩, step63315⟩, True.intro⟩, True.intro⟩, step63316⟩, step63317⟩, step63318⟩, step63319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13688 : Forces 13 101 8 [1,4,0,0,3,7,0,0,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29742
  decide +kernel

end Pure13L101
