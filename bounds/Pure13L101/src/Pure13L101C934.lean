import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33097 : Forces 13 101 9 [1,3,0,6,0,0,7,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step33098 : Forces 13 101 9 [1,3,8,6,0,0,7,0,5,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step71032 : Forces 13 101 10 [1,3,0,6,8,0,7,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step71033 : Forces 13 101 10 [1,3,9,6,8,0,7,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step129016 : Forces 13 101 11 [1,3,0,6,8,9,7,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step129017 : Forces 13 101 11 [1,3,10,6,8,9,7,0,5,0,0,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step129018 : Forces 13 101 11 [1,3,0,6,8,9,7,10,5,0,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step203705 : Forces 13 101 12 [1,3,0,6,8,9,7,0,5,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step203706 : Forces 13 101 12 [1,3,11,6,8,9,7,0,5,10,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step203707 : Forces 13 101 12 [1,3,0,6,8,9,7,11,5,10,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step203708 : Forces 13 101 12 [1,3,0,6,8,9,7,0,5,10,11,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step129019 : Forces 13 101 11 [1,3,0,6,8,9,7,0,5,10,0,2] [] Required := by
  refine splitGap ?_ step203705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203707⟩, True.intro⟩, True.intro⟩, step203708⟩, True.intro⟩
  decide +kernel

theorem step203709 : Forces 13 101 12 [1,3,0,6,8,9,7,0,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step203710 : Forces 13 101 12 [1,3,11,6,8,9,7,0,5,0,10,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step203711 : Forces 13 101 12 [1,3,0,6,8,9,7,11,5,0,10,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step203712 : Forces 13 101 12 [1,3,0,6,8,9,7,0,5,11,10,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step129020 : Forces 13 101 11 [1,3,0,6,8,9,7,0,5,0,10,2] [] Required := by
  refine splitGap ?_ step203709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203711⟩, True.intro⟩, step203712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71034 : Forces 13 101 10 [1,3,0,6,8,9,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129018⟩, True.intro⟩, step129019⟩, step129020⟩, True.intro⟩
  decide +kernel

theorem step71035 : Forces 13 101 10 [1,3,0,6,8,0,7,9,5,0,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step71036 : Forces 13 101 10 [1,3,0,6,8,0,7,0,5,9,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step129021 : Forces 13 101 11 [1,3,0,6,8,0,7,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129022 : Forces 13 101 11 [1,3,10,6,8,0,7,0,5,0,9,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step294440 : Forces 13 101 13 [1,3,0,6,8,10,7,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294441 : Forces 13 101 13 [1,3,12,6,8,10,7,0,5,0,9,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step294442 : Forces 13 101 13 [1,3,0,6,8,10,7,12,5,0,9,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step294443 : Forces 13 101 13 [1,3,0,6,8,10,7,0,5,12,9,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step203713 : Forces 13 101 12 [1,3,0,6,8,10,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294442⟩, True.intro⟩, step294443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129023 : Forces 13 101 11 [1,3,0,6,8,10,7,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203713
  decide +kernel

theorem step129024 : Forces 13 101 11 [1,3,0,6,8,0,7,10,5,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step294444 : Forces 13 101 13 [1,3,0,6,8,0,7,0,5,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step294445 : Forces 13 101 13 [1,3,12,6,8,0,7,0,5,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step294446 : Forces 13 101 13 [1,3,0,6,8,12,7,0,5,10,9,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step294447 : Forces 13 101 13 [1,3,0,6,8,0,7,12,5,10,9,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step203714 : Forces 13 101 12 [1,3,0,6,8,0,7,0,5,10,9,2] [] Required := by
  refine splitGap ?_ step294444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294445⟩, True.intro⟩, True.intro⟩, step294446⟩, True.intro⟩, step294447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129025 : Forces 13 101 11 [1,3,0,6,8,0,7,0,5,10,9,2] [] Required := by
  refine advance 10 12 ?_ step203714
  decide +kernel

theorem step71037 : Forces 13 101 10 [1,3,0,6,8,0,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129022⟩, True.intro⟩, True.intro⟩, step129023⟩, True.intro⟩, step129024⟩, True.intro⟩, step129025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33099 : Forces 13 101 9 [1,3,0,6,8,0,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71033⟩, True.intro⟩, True.intro⟩, step71034⟩, True.intro⟩, step71035⟩, True.intro⟩, step71036⟩, step71037⟩, True.intro⟩
  decide +kernel

theorem step71038 : Forces 13 101 10 [1,3,0,6,0,8,7,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step71039 : Forces 13 101 10 [1,3,9,6,0,8,7,0,5,0,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step71040 : Forces 13 101 10 [1,3,0,6,9,8,7,0,5,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step129026 : Forces 13 101 11 [1,3,0,6,0,8,7,9,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step129027 : Forces 13 101 11 [1,3,10,6,0,8,7,9,5,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step129028 : Forces 13 101 11 [1,3,0,6,10,8,7,9,5,0,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step129029 : Forces 13 101 11 [1,3,0,6,0,8,7,9,5,10,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step203715 : Forces 13 101 12 [1,3,0,6,0,8,7,9,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step203716 : Forces 13 101 12 [1,3,11,6,0,8,7,9,5,0,10,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step203717 : Forces 13 101 12 [1,3,0,6,11,8,7,9,5,0,10,2] [] Required := by
  refine priced 9999 [(577,p 0x19314918a40c51c528c34618830c2),(192,p 0xc98a48c520528e2c418820c2),(577,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step203718 : Forces 13 101 12 [1,3,0,6,0,8,7,9,5,11,10,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step129030 : Forces 13 101 11 [1,3,0,6,0,8,7,9,5,0,10,2] [] Required := by
  refine splitGap ?_ step203715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203716⟩, True.intro⟩, step203717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71041 : Forces 13 101 10 [1,3,0,6,0,8,7,9,5,0,0,2] [] Required := by
  refine splitGap ?_ step129026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129027⟩, True.intro⟩, step129028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129029⟩, step129030⟩, True.intro⟩
  decide +kernel

theorem step71042 : Forces 13 101 10 [1,3,0,6,0,8,7,0,5,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step129031 : Forces 13 101 11 [1,3,0,6,0,8,7,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step129032 : Forces 13 101 11 [1,3,10,6,0,8,7,0,5,0,9,2] [] Required := by
  refine priced 3 [(1,p 0xb94a49321071a2948)] ?_
  decide +kernel

theorem step294448 : Forces 13 101 13 [1,3,0,6,10,8,7,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294449 : Forces 13 101 13 [1,3,12,6,10,8,7,0,5,0,9,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step294450 : Forces 13 101 13 [1,3,0,6,10,8,7,12,5,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step372643 : Forces 13 101 14 [1,3,0,6,10,8,7,0,5,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step372644 : Forces 13 101 14 [1,3,13,6,10,8,7,0,5,12,9,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step372645 : Forces 13 101 14 [1,3,0,6,10,8,7,13,5,12,9,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step294451 : Forces 13 101 13 [1,3,0,6,10,8,7,0,5,12,9,2] [] Required := by
  refine splitGap ?_ step372643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203719 : Forces 13 101 12 [1,3,0,6,10,8,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294450⟩, True.intro⟩, step294451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129033 : Forces 13 101 11 [1,3,0,6,10,8,7,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203719
  decide +kernel

theorem step129034 : Forces 13 101 11 [1,3,0,6,0,8,7,10,5,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step129035 : Forces 13 101 11 [1,3,0,6,0,8,7,0,5,10,9,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step71043 : Forces 13 101 10 [1,3,0,6,0,8,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129032⟩, True.intro⟩, step129033⟩, True.intro⟩, True.intro⟩, step129034⟩, True.intro⟩, step129035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33100 : Forces 13 101 9 [1,3,0,6,0,8,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71039⟩, True.intro⟩, step71040⟩, True.intro⟩, True.intro⟩, step71041⟩, True.intro⟩, step71042⟩, step71043⟩, True.intro⟩
  decide +kernel

theorem step71044 : Forces 13 101 10 [1,3,0,6,0,0,7,8,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step71045 : Forces 13 101 10 [1,3,9,6,0,0,7,8,5,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step71046 : Forces 13 101 10 [1,3,0,6,9,0,7,8,5,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step129036 : Forces 13 101 11 [1,3,0,6,0,9,7,8,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step129037 : Forces 13 101 11 [1,3,10,6,0,9,7,8,5,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step129038 : Forces 13 101 11 [1,3,0,6,10,9,7,8,5,0,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step129039 : Forces 13 101 11 [1,3,0,6,0,9,7,8,5,10,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step203720 : Forces 13 101 12 [1,3,0,6,0,9,7,8,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step203721 : Forces 13 101 12 [1,3,11,6,0,9,7,8,5,0,10,2] [] Required := by
  refine collision 1 4 6 9 20 ?_
  decide +kernel

theorem step203722 : Forces 13 101 12 [1,3,0,6,11,9,7,8,5,0,10,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step203723 : Forces 13 101 12 [1,3,0,6,0,9,7,8,5,11,10,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step129040 : Forces 13 101 11 [1,3,0,6,0,9,7,8,5,0,10,2] [] Required := by
  refine splitGap ?_ step203720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203721⟩, True.intro⟩, step203722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71047 : Forces 13 101 10 [1,3,0,6,0,9,7,8,5,0,0,2] [] Required := by
  refine splitGap ?_ step129036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129037⟩, True.intro⟩, step129038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129039⟩, step129040⟩, True.intro⟩
  decide +kernel

theorem step71048 : Forces 13 101 10 [1,3,0,6,0,0,7,8,5,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step129041 : Forces 13 101 11 [1,3,0,6,0,0,7,8,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step129042 : Forces 13 101 11 [1,3,10,6,0,0,7,8,5,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step129043 : Forces 13 101 11 [1,3,0,6,10,0,7,8,5,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step294452 : Forces 13 101 13 [1,3,0,6,0,10,7,8,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294453 : Forces 13 101 13 [1,3,12,6,0,10,7,8,5,0,9,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step294454 : Forces 13 101 13 [1,3,0,6,12,10,7,8,5,0,9,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step294455 : Forces 13 101 13 [1,3,0,6,0,10,7,8,5,12,9,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step203724 : Forces 13 101 12 [1,3,0,6,0,10,7,8,5,0,9,2] [] Required := by
  refine splitGap ?_ step294452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294453⟩, True.intro⟩, step294454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129044 : Forces 13 101 11 [1,3,0,6,0,10,7,8,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203724
  decide +kernel

theorem step129045 : Forces 13 101 11 [1,3,0,6,0,0,7,8,5,10,9,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step71049 : Forces 13 101 10 [1,3,0,6,0,0,7,8,5,0,9,2] [] Required := by
  refine splitGap ?_ step129041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129042⟩, True.intro⟩, step129043⟩, step129044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33101 : Forces 13 101 9 [1,3,0,6,0,0,7,8,5,0,0,2] [] Required := by
  refine splitGap ?_ step71044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71045⟩, True.intro⟩, step71046⟩, step71047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71048⟩, step71049⟩, True.intro⟩
  decide +kernel

theorem step71050 : Forces 13 101 10 [1,3,0,6,0,0,7,0,5,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71051 : Forces 13 101 10 [1,3,9,6,0,0,7,0,5,8,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step129046 : Forces 13 101 11 [1,3,0,6,9,0,7,0,5,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129047 : Forces 13 101 11 [1,3,10,6,9,0,7,0,5,8,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step203725 : Forces 13 101 12 [1,3,0,6,9,10,7,0,5,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step203726 : Forces 13 101 12 [1,3,11,6,9,10,7,0,5,8,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step203727 : Forces 13 101 12 [1,3,0,6,9,10,7,11,5,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step203728 : Forces 13 101 12 [1,3,0,6,9,10,7,0,5,8,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step129048 : Forces 13 101 11 [1,3,0,6,9,10,7,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step203725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203727⟩, True.intro⟩, True.intro⟩, step203728⟩, True.intro⟩
  decide +kernel

theorem step129049 : Forces 13 101 11 [1,3,0,6,9,0,7,10,5,8,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step203729 : Forces 13 101 12 [1,3,0,6,9,0,7,0,5,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step203730 : Forces 13 101 12 [1,3,11,6,9,0,7,0,5,8,10,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step203731 : Forces 13 101 12 [1,3,0,6,9,11,7,0,5,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step203732 : Forces 13 101 12 [1,3,0,6,9,0,7,11,5,8,10,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step129050 : Forces 13 101 11 [1,3,0,6,9,0,7,0,5,8,10,2] [] Required := by
  refine splitGap ?_ step203729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203730⟩, True.intro⟩, True.intro⟩, step203731⟩, True.intro⟩, step203732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71052 : Forces 13 101 10 [1,3,0,6,9,0,7,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step129046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129047⟩, True.intro⟩, True.intro⟩, step129048⟩, True.intro⟩, step129049⟩, True.intro⟩, True.intro⟩, step129050⟩, True.intro⟩
  decide +kernel

theorem step71053 : Forces 13 101 10 [1,3,0,6,0,9,7,0,5,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step71054 : Forces 13 101 10 [1,3,0,6,0,0,7,9,5,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step129051 : Forces 13 101 11 [1,3,0,6,0,0,7,0,5,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step129052 : Forces 13 101 11 [1,3,10,6,0,0,7,0,5,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step294456 : Forces 13 101 13 [1,3,0,6,10,0,7,0,5,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step294457 : Forces 13 101 13 [1,3,12,6,10,0,7,0,5,8,9,2] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step294458 : Forces 13 101 13 [1,3,0,6,10,12,7,0,5,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step294459 : Forces 13 101 13 [1,3,0,6,10,0,7,12,5,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step203733 : Forces 13 101 12 [1,3,0,6,10,0,7,0,5,8,9,2] [] Required := by
  refine splitGap ?_ step294456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294457⟩, True.intro⟩, True.intro⟩, step294458⟩, True.intro⟩, step294459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129053 : Forces 13 101 11 [1,3,0,6,10,0,7,0,5,8,9,2] [] Required := by
  refine advance 10 12 ?_ step203733
  decide +kernel

theorem step129054 : Forces 13 101 11 [1,3,0,6,0,10,7,0,5,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step129055 : Forces 13 101 11 [1,3,0,6,0,0,7,10,5,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step71055 : Forces 13 101 10 [1,3,0,6,0,0,7,0,5,8,9,2] [] Required := by
  refine splitGap ?_ step129051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129052⟩, True.intro⟩, step129053⟩, step129054⟩, True.intro⟩, step129055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33102 : Forces 13 101 9 [1,3,0,6,0,0,7,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step71050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71051⟩, True.intro⟩, step71052⟩, step71053⟩, True.intro⟩, step71054⟩, True.intro⟩, True.intro⟩, step71055⟩, True.intro⟩
  decide +kernel

theorem step71056 : Forces 13 101 10 [1,3,0,6,0,0,7,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71057 : Forces 13 101 10 [1,3,9,6,0,0,7,0,5,0,8,2] [] Required := by
  refine priced 10001 [(541,p 0x193149264a0e44f18a40a51852882942),(1621,p 0x3252924c941c79a2948),(270,p 0x52944c841c79a2948)] ?_
  decide +kernel

theorem step203734 : Forces 13 101 12 [1,3,0,6,9,0,7,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step203735 : Forces 13 101 12 [1,3,11,6,9,0,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step294460 : Forces 13 101 13 [1,3,0,6,9,11,7,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294461 : Forces 13 101 13 [1,3,12,6,9,11,7,0,5,0,8,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step372646 : Forces 13 101 14 [1,3,0,6,9,11,7,12,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372647 : Forces 13 101 14 [1,3,13,6,9,11,7,12,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step372648 : Forces 13 101 14 [1,3,0,6,9,11,7,12,5,13,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step294462 : Forces 13 101 13 [1,3,0,6,9,11,7,12,5,0,8,2] [] Required := by
  refine splitGap ?_ step372646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294463 : Forces 13 101 13 [1,3,0,6,9,11,7,0,5,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step203736 : Forces 13 101 12 [1,3,0,6,9,11,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294462⟩, True.intro⟩, step294463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294464 : Forces 13 101 13 [1,3,0,6,9,0,7,11,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294465 : Forces 13 101 13 [1,3,12,6,9,0,7,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step372649 : Forces 13 101 14 [1,3,0,6,9,12,7,11,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372650 : Forces 13 101 14 [1,3,13,6,9,12,7,11,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step372651 : Forces 13 101 14 [1,3,0,6,9,12,7,11,5,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step294466 : Forces 13 101 13 [1,3,0,6,9,12,7,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step372649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294467 : Forces 13 101 13 [1,3,0,6,9,0,7,11,5,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step203737 : Forces 13 101 12 [1,3,0,6,9,0,7,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step294464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294465⟩, True.intro⟩, True.intro⟩, step294466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294468 : Forces 13 101 13 [1,3,0,6,9,0,7,0,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step294469 : Forces 13 101 13 [1,3,12,6,9,0,7,0,5,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step294470 : Forces 13 101 13 [1,3,0,6,9,12,7,0,5,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step294471 : Forces 13 101 13 [1,3,0,6,9,0,7,12,5,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step203738 : Forces 13 101 12 [1,3,0,6,9,0,7,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step294468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294469⟩, True.intro⟩, True.intro⟩, step294470⟩, True.intro⟩, step294471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129056 : Forces 13 101 11 [1,3,0,6,9,0,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step203734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203735⟩, True.intro⟩, True.intro⟩, step203736⟩, True.intro⟩, step203737⟩, True.intro⟩, step203738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71058 : Forces 13 101 10 [1,3,0,6,9,0,7,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129056
  decide +kernel

theorem step203739 : Forces 13 101 12 [1,3,0,6,0,9,7,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step294472 : Forces 13 101 13 [1,3,11,6,0,9,7,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step294473 : Forces 13 101 13 [1,3,11,6,12,9,7,0,5,0,8,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step294474 : Forces 13 101 13 [1,3,11,6,0,9,7,12,5,0,8,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step294475 : Forces 13 101 13 [1,3,11,6,0,9,7,0,5,12,8,2] [] Required := by
  refine collision 1 4 9 11 20 ?_
  decide +kernel

theorem step203740 : Forces 13 101 12 [1,3,11,6,0,9,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294473⟩, True.intro⟩, True.intro⟩, step294474⟩, True.intro⟩, step294475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294476 : Forces 13 101 13 [1,3,0,6,11,9,7,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294477 : Forces 13 101 13 [1,3,12,6,11,9,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step294478 : Forces 13 101 13 [1,3,0,6,11,9,7,12,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step294479 : Forces 13 101 13 [1,3,0,6,11,9,7,0,5,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step203741 : Forces 13 101 12 [1,3,0,6,11,9,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294478⟩, True.intro⟩, step294479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203742 : Forces 13 101 12 [1,3,0,6,0,9,7,11,5,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step203743 : Forces 13 101 12 [1,3,0,6,0,9,7,0,5,11,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step129057 : Forces 13 101 11 [1,3,0,6,0,9,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step203739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203740⟩, True.intro⟩, step203741⟩, True.intro⟩, True.intro⟩, step203742⟩, True.intro⟩, step203743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71059 : Forces 13 101 10 [1,3,0,6,0,9,7,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129057
  decide +kernel

theorem step203744 : Forces 13 101 12 [1,3,0,6,0,0,7,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step203745 : Forces 13 101 12 [1,3,11,6,0,0,7,9,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step294480 : Forces 13 101 13 [1,3,0,6,11,0,7,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294481 : Forces 13 101 13 [1,3,12,6,11,0,7,9,5,0,8,2] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step372652 : Forces 13 101 14 [1,3,0,6,11,12,7,9,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372653 : Forces 13 101 14 [1,3,13,6,11,12,7,9,5,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step372654 : Forces 13 101 14 [1,3,0,6,11,12,7,9,5,13,8,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step294482 : Forces 13 101 13 [1,3,0,6,11,12,7,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step372652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294483 : Forces 13 101 13 [1,3,0,6,11,0,7,9,5,12,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step203746 : Forces 13 101 12 [1,3,0,6,11,0,7,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step294480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294481⟩, True.intro⟩, True.intro⟩, step294482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294484 : Forces 13 101 13 [1,3,0,6,0,11,7,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294485 : Forces 13 101 13 [1,3,12,6,0,11,7,9,5,0,8,2] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step294486 : Forces 13 101 13 [1,3,0,6,12,11,7,9,5,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step294487 : Forces 13 101 13 [1,3,0,6,0,11,7,9,5,12,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step203747 : Forces 13 101 12 [1,3,0,6,0,11,7,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step294484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294485⟩, True.intro⟩, step294486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203748 : Forces 13 101 12 [1,3,0,6,0,0,7,9,5,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step129058 : Forces 13 101 11 [1,3,0,6,0,0,7,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step203744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203745⟩, True.intro⟩, step203746⟩, step203747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71060 : Forces 13 101 10 [1,3,0,6,0,0,7,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129058
  decide +kernel

theorem step203749 : Forces 13 101 12 [1,3,0,6,0,0,7,0,5,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step203750 : Forces 13 101 12 [1,3,11,6,0,0,7,0,5,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step203751 : Forces 13 101 12 [1,3,0,6,11,0,7,0,5,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step294488 : Forces 13 101 13 [1,3,0,6,0,11,7,0,5,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step294489 : Forces 13 101 13 [1,3,12,6,0,11,7,0,5,9,8,2] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step294490 : Forces 13 101 13 [1,3,0,6,12,11,7,0,5,9,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step294491 : Forces 13 101 13 [1,3,0,6,0,11,7,12,5,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step203752 : Forces 13 101 12 [1,3,0,6,0,11,7,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step294488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294489⟩, True.intro⟩, step294490⟩, True.intro⟩, True.intro⟩, step294491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203753 : Forces 13 101 12 [1,3,0,6,0,0,7,11,5,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step129059 : Forces 13 101 11 [1,3,0,6,0,0,7,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step203749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203750⟩, True.intro⟩, step203751⟩, step203752⟩, True.intro⟩, step203753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71061 : Forces 13 101 10 [1,3,0,6,0,0,7,0,5,9,8,2] [] Required := by
  refine advance 10 12 ?_ step129059
  decide +kernel

theorem step33103 : Forces 13 101 9 [1,3,0,6,0,0,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step71056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71057⟩, True.intro⟩, step71058⟩, step71059⟩, True.intro⟩, step71060⟩, True.intro⟩, step71061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14647 : Forces 13 101 8 [1,3,0,6,0,0,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33098⟩, True.intro⟩, step33099⟩, step33100⟩, True.intro⟩, step33101⟩, True.intro⟩, step33102⟩, step33103⟩, True.intro⟩
  decide +kernel

end Pure13L101
