import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43369 : Forces 13 101 9 [1,0,0,6,0,0,0,7,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d34472905962882),(1,p 0x3262924d13c62904922082),(1,p 0x629444f34529038e1882)] ?_
  decide +kernel

theorem step153304 : Forces 13 101 11 [1,8,0,6,0,0,0,7,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step153305 : Forces 13 101 11 [1,8,10,6,0,0,0,7,4,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x64c52462904d13462902946),(4445,p 0x79a294a)] ?_
  decide +kernel

theorem step329971 : Forces 13 101 13 [1,8,0,6,10,0,0,7,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step329972 : Forces 13 101 13 [1,8,12,6,10,0,0,7,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188)] ?_
  decide +kernel

theorem step395021 : Forces 13 101 14 [1,8,0,6,10,12,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step395022 : Forces 13 101 14 [1,8,13,6,10,12,0,7,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step428639 : Forces 13 101 15 [1,8,0,6,10,12,13,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428640 : Forces 13 101 15 [1,8,14,6,10,12,13,7,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step428641 : Forces 13 101 15 [1,8,0,6,10,12,13,7,4,14,3,2] [] Required := by
  refine collision 3 6 7 11 28 ?_
  decide +kernel

theorem step395023 : Forces 13 101 14 [1,8,0,6,10,12,13,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395024 : Forces 13 101 14 [1,8,0,6,10,12,0,7,4,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step329973 : Forces 13 101 13 [1,8,0,6,10,12,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395023⟩, True.intro⟩, True.intro⟩, step395024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395025 : Forces 13 101 14 [1,8,0,6,10,0,12,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step395026 : Forces 13 101 14 [1,8,13,6,10,0,12,7,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step395027 : Forces 13 101 14 [1,8,0,6,10,13,12,7,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step395028 : Forces 13 101 14 [1,8,0,6,10,0,12,7,4,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step329974 : Forces 13 101 13 [1,8,0,6,10,0,12,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395026⟩, True.intro⟩, True.intro⟩, step395027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329975 : Forces 13 101 13 [1,8,0,6,10,0,0,7,4,12,3,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step234600 : Forces 13 101 12 [1,8,0,6,10,0,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step329971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329972⟩, True.intro⟩, True.intro⟩, step329973⟩, step329974⟩, True.intro⟩, True.intro⟩, step329975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153306 : Forces 13 101 11 [1,8,0,6,10,0,0,7,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step234600
  decide +kernel

theorem step329976 : Forces 13 101 13 [1,8,0,6,0,10,0,7,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step395029 : Forces 13 101 14 [1,8,12,6,0,10,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428642 : Forces 13 101 15 [1,8,12,6,13,10,0,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428643 : Forces 13 101 15 [1,8,12,6,13,10,14,7,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step428644 : Forces 13 101 15 [1,8,12,6,13,10,0,7,4,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step395030 : Forces 13 101 14 [1,8,12,6,13,10,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428643⟩, True.intro⟩, True.intro⟩, step428644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395031 : Forces 13 101 14 [1,8,12,6,0,10,13,7,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step395032 : Forces 13 101 14 [1,8,12,6,0,10,0,7,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step329977 : Forces 13 101 13 [1,8,12,6,0,10,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395030⟩, True.intro⟩, step395031⟩, True.intro⟩, True.intro⟩, step395032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395033 : Forces 13 101 14 [1,8,0,6,12,10,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step395034 : Forces 13 101 14 [1,8,13,6,12,10,0,7,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step428645 : Forces 13 101 15 [1,8,0,6,12,10,13,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428646 : Forces 13 101 15 [1,8,14,6,12,10,13,7,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step428647 : Forces 13 101 15 [1,8,0,6,12,10,13,7,4,14,3,2] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step395035 : Forces 13 101 14 [1,8,0,6,12,10,13,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395036 : Forces 13 101 14 [1,8,0,6,12,10,0,7,4,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step329978 : Forces 13 101 13 [1,8,0,6,12,10,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395035⟩, True.intro⟩, True.intro⟩, step395036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395037 : Forces 13 101 14 [1,8,0,6,0,10,12,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step395038 : Forces 13 101 14 [1,8,13,6,0,10,12,7,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step395039 : Forces 13 101 14 [1,8,0,6,13,10,12,7,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step395040 : Forces 13 101 14 [1,8,0,6,0,10,12,7,4,13,3,2] [] Required := by
  refine collision 5 7 8 12 22 ?_
  decide +kernel

theorem step329979 : Forces 13 101 13 [1,8,0,6,0,10,12,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395038⟩, True.intro⟩, step395039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329980 : Forces 13 101 13 [1,8,0,6,0,10,0,7,4,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step234601 : Forces 13 101 12 [1,8,0,6,0,10,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step329976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329977⟩, True.intro⟩, step329978⟩, True.intro⟩, step329979⟩, True.intro⟩, True.intro⟩, step329980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153307 : Forces 13 101 11 [1,8,0,6,0,10,0,7,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step234601
  decide +kernel

theorem step329981 : Forces 13 101 13 [1,8,0,6,0,0,10,7,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step329982 : Forces 13 101 13 [1,8,12,6,0,0,10,7,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step395041 : Forces 13 101 14 [1,8,0,6,12,0,10,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step395042 : Forces 13 101 14 [1,8,13,6,12,0,10,7,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step428648 : Forces 13 101 15 [1,8,0,6,12,13,10,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428649 : Forces 13 101 15 [1,8,14,6,12,13,10,7,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 23 ?_
  decide +kernel

theorem step428650 : Forces 13 101 15 [1,8,0,6,12,13,10,7,4,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step395043 : Forces 13 101 14 [1,8,0,6,12,13,10,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395044 : Forces 13 101 14 [1,8,0,6,12,0,10,7,4,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step329983 : Forces 13 101 13 [1,8,0,6,12,0,10,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395042⟩, True.intro⟩, True.intro⟩, step395043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395045 : Forces 13 101 14 [1,8,0,6,0,12,10,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step395046 : Forces 13 101 14 [1,8,13,6,0,12,10,7,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step428651 : Forces 13 101 15 [1,8,0,6,13,12,10,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428652 : Forces 13 101 15 [1,8,14,6,13,12,10,7,4,0,3,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step428653 : Forces 13 101 15 [1,8,0,6,13,12,10,7,4,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step395047 : Forces 13 101 14 [1,8,0,6,13,12,10,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395048 : Forces 13 101 14 [1,8,0,6,0,12,10,7,4,13,3,2] [] Required := by
  refine collision 5 7 8 12 22 ?_
  decide +kernel

theorem step329984 : Forces 13 101 13 [1,8,0,6,0,12,10,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395046⟩, True.intro⟩, step395047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329985 : Forces 13 101 13 [1,8,0,6,0,0,10,7,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step234602 : Forces 13 101 12 [1,8,0,6,0,0,10,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step329981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329982⟩, True.intro⟩, step329983⟩, step329984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153308 : Forces 13 101 11 [1,8,0,6,0,0,10,7,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step234602
  decide +kernel

theorem step153309 : Forces 13 101 11 [1,8,0,6,0,0,0,7,4,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step90202 : Forces 13 101 10 [1,8,0,6,0,0,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step153304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153305⟩, True.intro⟩, step153306⟩, step153307⟩, step153308⟩, True.intro⟩, True.intro⟩, step153309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43370 : Forces 13 101 9 [1,8,0,6,0,0,0,7,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90202
  decide +kernel

theorem step43371 : Forces 13 101 9 [1,0,8,6,0,0,0,7,4,0,3,2] [] Required := by
  refine priced 9998 [(341,p 0x32629231482a9a2394818a3162882),(227,p 0x32629231482699e314814a3162882),(568,p 0x3262922d482699e314814a3122082),(1023,p 0x3cd14a50a1082)] ?_
  decide +kernel

theorem step43372 : Forces 13 101 9 [1,0,0,6,8,0,0,7,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step90203 : Forces 13 101 10 [1,0,0,6,0,8,0,7,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step329986 : Forces 13 101 13 [1,9,0,6,0,8,0,7,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step395049 : Forces 13 101 14 [1,9,12,6,0,8,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step395050 : Forces 13 101 14 [1,9,12,6,13,8,0,7,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step395051 : Forces 13 101 14 [1,9,12,6,0,8,13,7,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step395052 : Forces 13 101 14 [1,9,12,6,0,8,0,7,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step329987 : Forces 13 101 13 [1,9,12,6,0,8,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395050⟩, True.intro⟩, step395051⟩, True.intro⟩, True.intro⟩, step395052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329988 : Forces 13 101 13 [1,9,0,6,12,8,0,7,4,0,3,2] [] Required := by
  refine priced 10002 [(426,p 0xc98a48c520a92730939439c834518828c2),(425,p 0xc98a48c520992730839439c834518828c2),(213,p 0x64c52462904c939839ca2c418820c2)] ?_
  decide +kernel

theorem step395053 : Forces 13 101 14 [1,9,0,6,0,8,12,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step395054 : Forces 13 101 14 [1,9,13,6,0,8,12,7,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step395055 : Forces 13 101 14 [1,9,0,6,13,8,12,7,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step395056 : Forces 13 101 14 [1,9,0,6,0,8,12,7,4,13,3,2] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step329989 : Forces 13 101 13 [1,9,0,6,0,8,12,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395054⟩, True.intro⟩, step395055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329990 : Forces 13 101 13 [1,9,0,6,0,8,0,7,4,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step234603 : Forces 13 101 12 [1,9,0,6,0,8,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step329986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329987⟩, True.intro⟩, step329988⟩, True.intro⟩, step329989⟩, True.intro⟩, True.intro⟩, step329990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153310 : Forces 13 101 11 [1,9,0,6,0,8,0,7,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step234603
  decide +kernel

theorem step90204 : Forces 13 101 10 [1,9,0,6,0,8,0,7,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153310
  decide +kernel

theorem step90205 : Forces 13 101 10 [1,0,9,6,0,8,0,7,4,0,3,2] [] Required := by
  refine priced 5000 [(53,p 0x19314918a41524e626394818a3162882),(213,p 0x19314918a41324e622314818a3162882),(319,p 0x19314916a41324e61e314818a3122082),(479,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step90206 : Forces 13 101 10 [1,0,0,6,9,8,0,7,4,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step90207 : Forces 13 101 10 [1,0,0,6,0,8,9,7,4,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x19314918a40c51c628c4c929079a3082),(435,p 0x64c5245a903c62905922082),(1304,p 0x38a1082)] ?_
  decide +kernel

theorem step90208 : Forces 13 101 10 [1,0,0,6,0,8,0,7,4,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step43373 : Forces 13 101 9 [1,0,0,6,0,8,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step90203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90204⟩, step90205⟩, True.intro⟩, step90206⟩, True.intro⟩, step90207⟩, True.intro⟩, True.intro⟩, step90208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43374 : Forces 13 101 9 [1,0,0,6,0,0,8,7,4,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a3934472906962882),(834,p 0x34529438a1082),(833,p 0x631838a1082)] ?_
  decide +kernel

theorem step43375 : Forces 13 101 9 [1,0,0,6,0,0,0,7,4,8,3,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step19373 : Forces 13 101 8 [1,0,0,6,0,0,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step43369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43370⟩, step43371⟩, True.intro⟩, step43372⟩, step43373⟩, step43374⟩, True.intro⟩, True.intro⟩, step43375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19374 : Forces 13 101 8 [1,0,0,6,0,0,0,0,4,7,3,2] [] Required := by
  refine priced 10 [(1,p 0x174d13c72905922082),(1,p 0x1344f34529038e1882)] ?_
  decide +kernel

theorem step19375 : Forces 13 101 8 [1,0,0,0,6,0,0,0,4,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
