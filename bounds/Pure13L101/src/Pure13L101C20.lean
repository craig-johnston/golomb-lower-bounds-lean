import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22032 : Forces 13 101 9 [1,2,0,7,0,0,4,0,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step22033 : Forces 13 101 9 [1,2,8,7,0,0,4,0,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step49727 : Forces 13 101 10 [1,2,0,7,8,0,4,0,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step49728 : Forces 13 101 10 [1,2,9,7,8,0,4,0,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49729 : Forces 13 101 10 [1,2,0,7,8,9,4,0,0,0,6,5] [] Required := by
  refine priced 9999 [(533,p 0x19657290712830841442082c518828c2),(134,p 0xcb29928388418420a2c518828c2),(533,p 0x6594c941c420c24418820c2),(133,p 0x6574c941c420c24418820c2)] ?_
  decide +kernel

theorem step49730 : Forces 13 101 10 [1,2,0,7,8,0,4,9,0,0,6,5] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964b4a0524e44831441882c518828c2),(222,p 0x1964a4a04a4e44831441882c518828c2),(222,p 0x1964a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step49731 : Forces 13 101 10 [1,2,0,7,8,0,4,0,9,0,6,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step49732 : Forces 13 101 10 [1,2,0,7,8,0,4,0,0,9,6,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step22034 : Forces 13 101 9 [1,2,0,7,8,0,4,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step49727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49728⟩, True.intro⟩, True.intro⟩, step49729⟩, True.intro⟩, step49730⟩, step49731⟩, step49732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49733 : Forces 13 101 10 [1,2,0,7,0,8,4,0,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step49734 : Forces 13 101 10 [1,2,9,7,0,8,4,0,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49735 : Forces 13 101 10 [1,2,0,7,9,8,4,0,0,0,6,5] [] Required := by
  refine priced 9999 [(533,p 0x19657290712830841442082c518828c2),(134,p 0xcb29928388418420a2c518828c2),(533,p 0x6594c941c420c24418820c2),(133,p 0x6574c941c420c24418820c2)] ?_
  decide +kernel

theorem step100338 : Forces 13 101 11 [1,2,0,7,0,8,4,9,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step100339 : Forces 13 101 11 [1,2,10,7,0,8,4,9,0,0,6,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step100340 : Forces 13 101 11 [1,2,0,7,10,8,4,9,0,0,6,5] [] Required := by
  refine priced 10002 [(1111,p 0x32c92940949c4a4c24418820c2),(556,p 0xcae4a5024418820c2),(555,p 0x5294)] ?_
  decide +kernel

theorem step100341 : Forces 13 101 11 [1,2,0,7,0,8,4,9,10,0,6,5] [] Required := by
  refine priced 10000 [(667,p 0x64c5245a9029472239482c518828c2),(666,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step100342 : Forces 13 101 11 [1,2,0,7,0,8,4,9,0,10,6,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step49736 : Forces 13 101 10 [1,2,0,7,0,8,4,9,0,0,6,5] [] Required := by
  refine splitGap ?_ step100338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100339⟩, True.intro⟩, step100340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100341⟩, step100342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49737 : Forces 13 101 10 [1,2,0,7,0,8,4,0,9,0,6,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step100343 : Forces 13 101 11 [1,2,0,7,0,8,4,0,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step100344 : Forces 13 101 11 [1,2,10,7,0,8,4,0,0,9,6,5] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step100345 : Forces 13 101 11 [1,2,0,7,10,8,4,0,0,9,6,5] [] Required := by
  refine priced 10002 [(476,p 0x657290712830841442082c518828c2),(476,p 0x194c941c420c24418820c2),(477,p 0x174c941c420c24418820c2)] ?_
  decide +kernel

theorem step349071 : Forces 13 101 14 [1,2,0,7,0,8,4,10,0,9,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349072 : Forces 13 101 14 [1,2,13,7,0,8,4,10,0,9,6,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349073 : Forces 13 101 14 [1,2,0,7,13,8,4,10,0,9,6,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step349074 : Forces 13 101 14 [1,2,0,7,0,8,4,10,13,9,6,5] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step253148 : Forces 13 101 13 [1,2,0,7,0,8,4,10,0,9,6,5] [] Required := by
  refine splitGap ?_ step349071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349072⟩, True.intro⟩, step349073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165794 : Forces 13 101 12 [1,2,0,7,0,8,4,10,0,9,6,5] [] Required := by
  refine advance 5 7 ?_ step253148
  decide +kernel

theorem step100346 : Forces 13 101 11 [1,2,0,7,0,8,4,10,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165794
  decide +kernel

theorem step100347 : Forces 13 101 11 [1,2,0,7,0,8,4,0,10,9,6,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49738 : Forces 13 101 10 [1,2,0,7,0,8,4,0,0,9,6,5] [] Required := by
  refine splitGap ?_ step100343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100344⟩, True.intro⟩, step100345⟩, True.intro⟩, True.intro⟩, step100346⟩, step100347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22035 : Forces 13 101 9 [1,2,0,7,0,8,4,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step49733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49734⟩, True.intro⟩, step49735⟩, True.intro⟩, True.intro⟩, step49736⟩, step49737⟩, step49738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49739 : Forces 13 101 10 [1,2,0,7,0,0,4,8,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step49740 : Forces 13 101 10 [1,2,9,7,0,0,4,8,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49741 : Forces 13 101 10 [1,2,0,7,9,0,4,8,0,0,6,5] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(555,p 0x1964a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step100348 : Forces 13 101 11 [1,2,0,7,0,9,4,8,0,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step100349 : Forces 13 101 11 [1,2,10,7,0,9,4,8,0,0,6,5] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step100350 : Forces 13 101 11 [1,2,0,7,10,9,4,8,0,0,6,5] [] Required := by
  refine priced 9997 [(357,p 0x32c98940a49c4a4c34518828c2),(714,p 0x1964a4a04a4e2c518828c2),(1072,p 0x2a4a52),(357,p 0x5294)] ?_
  decide +kernel

theorem step100351 : Forces 13 101 11 [1,2,0,7,0,9,4,8,10,0,6,5] [] Required := by
  refine priced 10000 [(667,p 0x64c5245a9029472239482c518828c2),(666,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step100352 : Forces 13 101 11 [1,2,0,7,0,9,4,8,0,10,6,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step49742 : Forces 13 101 10 [1,2,0,7,0,9,4,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step100348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100349⟩, True.intro⟩, step100350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100351⟩, step100352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49743 : Forces 13 101 10 [1,2,0,7,0,0,4,8,9,0,6,5] [] Required := by
  refine priced 10002 [(529,p 0x19314918a40b51c9a239482c518828c2),(265,p 0x19314914a40a51c9a239482c518828c2),(158,p 0x64b52499e314824418820c2),(159,p 0x64a52499e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step100353 : Forces 13 101 11 [1,2,0,7,0,0,4,8,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step100354 : Forces 13 101 11 [1,2,10,7,0,0,4,8,0,9,6,5] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step349075 : Forces 13 101 14 [1,2,0,7,10,0,4,8,0,9,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349076 : Forces 13 101 14 [1,2,13,7,10,0,4,8,0,9,6,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349077 : Forces 13 101 14 [1,2,0,7,10,13,4,8,0,9,6,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step349078 : Forces 13 101 14 [1,2,0,7,10,0,4,8,13,9,6,5] [] Required := by
  refine priced 84 [(3,p 0x4c9314418834518828c2),(6,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step253149 : Forces 13 101 13 [1,2,0,7,10,0,4,8,0,9,6,5] [] Required := by
  refine splitGap ?_ step349075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349076⟩, True.intro⟩, True.intro⟩, step349077⟩, True.intro⟩, True.intro⟩, step349078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165795 : Forces 13 101 12 [1,2,0,7,10,0,4,8,0,9,6,5] [] Required := by
  refine advance 6 8 ?_ step253149
  decide +kernel

theorem step100355 : Forces 13 101 11 [1,2,0,7,10,0,4,8,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165795
  decide +kernel

theorem step349079 : Forces 13 101 14 [1,2,0,7,0,10,4,8,0,9,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349080 : Forces 13 101 14 [1,2,13,7,0,10,4,8,0,9,6,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349081 : Forces 13 101 14 [1,2,0,7,13,10,4,8,0,9,6,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step349082 : Forces 13 101 14 [1,2,0,7,0,10,4,8,13,9,6,5] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step253150 : Forces 13 101 13 [1,2,0,7,0,10,4,8,0,9,6,5] [] Required := by
  refine splitGap ?_ step349079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349080⟩, True.intro⟩, step349081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165796 : Forces 13 101 12 [1,2,0,7,0,10,4,8,0,9,6,5] [] Required := by
  refine advance 6 8 ?_ step253150
  decide +kernel

theorem step100356 : Forces 13 101 11 [1,2,0,7,0,10,4,8,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165796
  decide +kernel

theorem step100357 : Forces 13 101 11 [1,2,0,7,0,0,4,8,10,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step49744 : Forces 13 101 10 [1,2,0,7,0,0,4,8,0,9,6,5] [] Required := by
  refine splitGap ?_ step100353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100354⟩, True.intro⟩, step100355⟩, step100356⟩, True.intro⟩, True.intro⟩, step100357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22036 : Forces 13 101 9 [1,2,0,7,0,0,4,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step49739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49740⟩, True.intro⟩, step49741⟩, step49742⟩, True.intro⟩, True.intro⟩, step49743⟩, step49744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49745 : Forces 13 101 10 [1,2,0,7,0,0,4,0,8,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step49746 : Forces 13 101 10 [1,2,9,7,0,0,4,0,8,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49747 : Forces 13 101 10 [1,2,0,7,9,0,4,0,8,0,6,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step49748 : Forces 13 101 10 [1,2,0,7,0,9,4,0,8,0,6,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step49749 : Forces 13 101 10 [1,2,0,7,0,0,4,9,8,0,6,5] [] Required := by
  refine priced 10002 [(529,p 0x19314918a40b51c9a239482c518828c2),(265,p 0x19314914a40a51c9a239482c518828c2),(158,p 0x64b52499e314824418820c2),(159,p 0x64a52499e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step49750 : Forces 13 101 10 [1,2,0,7,0,0,4,0,8,9,6,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step22037 : Forces 13 101 9 [1,2,0,7,0,0,4,0,8,0,6,5] [] Required := by
  refine splitGap ?_ step49745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49746⟩, True.intro⟩, step49747⟩, step49748⟩, True.intro⟩, step49749⟩, True.intro⟩, step49750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49751 : Forces 13 101 10 [1,2,0,7,0,0,4,0,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step49752 : Forces 13 101 10 [1,2,9,7,0,0,4,0,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100358 : Forces 13 101 11 [1,2,0,7,9,0,4,0,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step100359 : Forces 13 101 11 [1,2,10,7,9,0,4,0,0,8,6,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step100360 : Forces 13 101 11 [1,2,0,7,9,10,4,0,0,8,6,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step100361 : Forces 13 101 11 [1,2,0,7,9,0,4,10,0,8,6,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step100362 : Forces 13 101 11 [1,2,0,7,9,0,4,0,10,8,6,5] [] Required := by
  refine priced 10000 [(247,p 0x325a0e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2),(741,p 0x2a4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step49753 : Forces 13 101 10 [1,2,0,7,9,0,4,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step100358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100359⟩, True.intro⟩, True.intro⟩, step100360⟩, True.intro⟩, step100361⟩, step100362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100363 : Forces 13 101 11 [1,2,0,7,0,9,4,0,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step100364 : Forces 13 101 11 [1,2,10,7,0,9,4,0,0,8,6,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step100365 : Forces 13 101 11 [1,2,0,7,10,9,4,0,0,8,6,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step100366 : Forces 13 101 11 [1,2,0,7,0,9,4,10,0,8,6,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step100367 : Forces 13 101 11 [1,2,0,7,0,9,4,0,10,8,6,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49754 : Forces 13 101 10 [1,2,0,7,0,9,4,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step100363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100364⟩, True.intro⟩, step100365⟩, True.intro⟩, True.intro⟩, step100366⟩, step100367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100368 : Forces 13 101 11 [1,2,0,7,0,0,4,9,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step100369 : Forces 13 101 11 [1,2,10,7,0,0,4,9,0,8,6,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step253151 : Forces 13 101 13 [1,2,0,7,10,0,4,9,0,8,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step253152 : Forces 13 101 13 [1,2,12,7,10,0,4,9,0,8,6,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step432160 : Forces 13 101 16 [1,2,0,7,10,12,4,9,0,8,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432161 : Forces 13 101 16 [1,2,15,7,10,12,4,9,0,8,6,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step432162 : Forces 13 101 16 [1,2,0,7,10,12,4,9,15,8,6,5] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step403940 : Forces 13 101 15 [1,2,0,7,10,12,4,9,0,8,6,5] [] Required := by
  refine splitGap ?_ step432160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349083 : Forces 13 101 14 [1,2,0,7,10,12,4,9,0,8,6,5] [] Required := by
  refine advance 9 11 ?_ step403940
  decide +kernel

theorem step253153 : Forces 13 101 13 [1,2,0,7,10,12,4,9,0,8,6,5] [] Required := by
  refine advance 6 8 ?_ step349083
  decide +kernel

theorem step253154 : Forces 13 101 13 [1,2,0,7,10,0,4,9,12,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step165797 : Forces 13 101 12 [1,2,0,7,10,0,4,9,0,8,6,5] [] Required := by
  refine splitGap ?_ step253151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253152⟩, True.intro⟩, True.intro⟩, step253153⟩, True.intro⟩, True.intro⟩, step253154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100370 : Forces 13 101 11 [1,2,0,7,10,0,4,9,0,8,6,5] [] Required := by
  refine advance 10 12 ?_ step165797
  decide +kernel

theorem step100371 : Forces 13 101 11 [1,2,0,7,0,10,4,9,0,8,6,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step100372 : Forces 13 101 11 [1,2,0,7,0,0,4,9,10,8,6,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step49755 : Forces 13 101 10 [1,2,0,7,0,0,4,9,0,8,6,5] [] Required := by
  refine splitGap ?_ step100368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100369⟩, True.intro⟩, step100370⟩, step100371⟩, True.intro⟩, True.intro⟩, step100372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49756 : Forces 13 101 10 [1,2,0,7,0,0,4,0,9,8,6,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step22038 : Forces 13 101 9 [1,2,0,7,0,0,4,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step49751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49752⟩, True.intro⟩, step49753⟩, step49754⟩, True.intro⟩, step49755⟩, step49756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10343 : Forces 13 101 8 [1,2,0,7,0,0,4,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step22032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22033⟩, True.intro⟩, step22034⟩, step22035⟩, True.intro⟩, step22036⟩, step22037⟩, step22038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22039 : Forces 13 101 9 [1,2,0,0,7,0,4,0,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22040 : Forces 13 101 9 [1,2,8,0,7,0,4,0,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step49757 : Forces 13 101 10 [1,2,0,8,7,0,4,0,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step49758 : Forces 13 101 10 [1,2,9,8,7,0,4,0,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49759 : Forces 13 101 10 [1,2,0,8,7,9,4,0,0,0,6,5] [] Required := by
  refine priced 9999 [(533,p 0x19657290712830841442082c518828c2),(134,p 0xcb29928388418420a2c518828c2),(533,p 0x6594c941c420c24418820c2),(133,p 0x6574c941c420c24418820c2)] ?_
  decide +kernel

theorem step49760 : Forces 13 101 10 [1,2,0,8,7,0,4,9,0,0,6,5] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(555,p 0x1964a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step49761 : Forces 13 101 10 [1,2,0,8,7,0,4,0,9,0,6,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step49762 : Forces 13 101 10 [1,2,0,8,7,0,4,0,0,9,6,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step22041 : Forces 13 101 9 [1,2,0,8,7,0,4,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step49757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49758⟩, True.intro⟩, True.intro⟩, step49759⟩, True.intro⟩, step49760⟩, step49761⟩, step49762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49763 : Forces 13 101 10 [1,2,0,0,7,8,4,0,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step49764 : Forces 13 101 10 [1,2,9,0,7,8,4,0,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49765 : Forces 13 101 10 [1,2,0,9,7,8,4,0,0,0,6,5] [] Required := by
  refine priced 84 [(1,p 0x19659310716830a4144a083c718838c2),(3,p 0x196592d0714830941442083c718838c2),(4,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step49766 : Forces 13 101 10 [1,2,0,0,7,8,4,9,0,0,6,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step100373 : Forces 13 101 11 [1,2,0,0,7,8,4,0,9,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100374 : Forces 13 101 11 [1,2,10,0,7,8,4,0,9,0,6,5] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step100375 : Forces 13 101 11 [1,2,0,10,7,8,4,0,9,0,6,5] [] Required := by
  refine priced 9999 [(225,p 0xc98a499310718830a4144a083c718838c2),(37,p 0xc98a497290712830941442083c718838c2),(1011,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step100376 : Forces 13 101 11 [1,2,0,0,7,8,4,10,9,0,6,5] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step100377 : Forces 13 101 11 [1,2,0,0,7,8,4,0,9,10,6,5] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step49767 : Forces 13 101 10 [1,2,0,0,7,8,4,0,9,0,6,5] [] Required := by
  refine splitGap ?_ step100373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100374⟩, step100375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100376⟩, True.intro⟩, step100377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49768 : Forces 13 101 10 [1,2,0,0,7,8,4,0,0,9,6,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step22042 : Forces 13 101 9 [1,2,0,0,7,8,4,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step49763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49764⟩, step49765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49766⟩, step49767⟩, step49768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49769 : Forces 13 101 10 [1,2,0,0,7,0,4,8,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step49770 : Forces 13 101 10 [1,2,9,0,7,0,4,8,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49771 : Forces 13 101 10 [1,2,0,9,7,0,4,8,0,0,6,5] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(555,p 0x1964a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step49772 : Forces 13 101 10 [1,2,0,0,7,9,4,8,0,0,6,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step49773 : Forces 13 101 10 [1,2,0,0,7,0,4,8,9,0,6,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step100378 : Forces 13 101 11 [1,2,0,0,7,0,4,8,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step100379 : Forces 13 101 11 [1,2,10,0,7,0,4,8,0,9,6,5] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step349084 : Forces 13 101 14 [1,2,0,10,7,0,4,8,0,9,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349085 : Forces 13 101 14 [1,2,13,10,7,0,4,8,0,9,6,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349086 : Forces 13 101 14 [1,2,0,10,7,13,4,8,0,9,6,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step349087 : Forces 13 101 14 [1,2,0,10,7,0,4,8,13,9,6,5] [] Required := by
  refine priced 84 [(3,p 0x4c9314418834518828c2),(6,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step253155 : Forces 13 101 13 [1,2,0,10,7,0,4,8,0,9,6,5] [] Required := by
  refine splitGap ?_ step349084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349085⟩, True.intro⟩, True.intro⟩, step349086⟩, True.intro⟩, True.intro⟩, step349087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165798 : Forces 13 101 12 [1,2,0,10,7,0,4,8,0,9,6,5] [] Required := by
  refine advance 6 8 ?_ step253155
  decide +kernel

theorem step100380 : Forces 13 101 11 [1,2,0,10,7,0,4,8,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165798
  decide +kernel

theorem step100381 : Forces 13 101 11 [1,2,0,0,7,10,4,8,0,9,6,5] [] Required := by
  refine priced 10006 [(556,p 0x64c4a05a4e252612929134618830c2),(555,p 0xa92940b1c318818c2),(556,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step100382 : Forces 13 101 11 [1,2,0,0,7,0,4,8,10,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step49774 : Forces 13 101 10 [1,2,0,0,7,0,4,8,0,9,6,5] [] Required := by
  refine splitGap ?_ step100378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100379⟩, step100380⟩, True.intro⟩, step100381⟩, True.intro⟩, True.intro⟩, step100382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22043 : Forces 13 101 9 [1,2,0,0,7,0,4,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step49769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49770⟩, step49771⟩, True.intro⟩, step49772⟩, True.intro⟩, True.intro⟩, step49773⟩, step49774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49775 : Forces 13 101 10 [1,2,0,0,7,0,4,0,8,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49776 : Forces 13 101 10 [1,2,9,0,7,0,4,0,8,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49777 : Forces 13 101 10 [1,2,0,9,7,0,4,0,8,0,6,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step100383 : Forces 13 101 11 [1,2,0,0,7,9,4,0,8,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100384 : Forces 13 101 11 [1,2,10,0,7,9,4,0,8,0,6,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step100385 : Forces 13 101 11 [1,2,0,10,7,9,4,0,8,0,6,5] [] Required := by
  refine priced 9999 [(225,p 0xc98a499310718830a4144a083c718838c2),(37,p 0xc98a497290712830941442083c718838c2),(1011,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step100386 : Forces 13 101 11 [1,2,0,0,7,9,4,10,8,0,6,5] [] Required := by
  refine priced 10004 [(333,p 0xc98a48c520628e314614a29134618830c2),(334,p 0x64c52462902d4714a31134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step100387 : Forces 13 101 11 [1,2,0,0,7,9,4,0,8,10,6,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step49778 : Forces 13 101 10 [1,2,0,0,7,9,4,0,8,0,6,5] [] Required := by
  refine splitGap ?_ step100383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100384⟩, step100385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100386⟩, True.intro⟩, step100387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49779 : Forces 13 101 10 [1,2,0,0,7,0,4,9,8,0,6,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step100388 : Forces 13 101 11 [1,2,0,0,7,0,4,0,8,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step100389 : Forces 13 101 11 [1,2,10,0,7,0,4,0,8,9,6,5] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(833,p 0x264a0e3c73142908)] ?_
  decide +kernel

theorem step100390 : Forces 13 101 11 [1,2,0,10,7,0,4,0,8,9,6,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step100391 : Forces 13 101 11 [1,2,0,0,7,10,4,0,8,9,6,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step100392 : Forces 13 101 11 [1,2,0,0,7,0,4,10,8,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step49780 : Forces 13 101 10 [1,2,0,0,7,0,4,0,8,9,6,5] [] Required := by
  refine splitGap ?_ step100388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100389⟩, step100390⟩, True.intro⟩, step100391⟩, True.intro⟩, step100392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22044 : Forces 13 101 9 [1,2,0,0,7,0,4,0,8,0,6,5] [] Required := by
  refine splitGap ?_ step49775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49776⟩, step49777⟩, True.intro⟩, step49778⟩, True.intro⟩, step49779⟩, True.intro⟩, step49780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49781 : Forces 13 101 10 [1,2,0,0,7,0,4,0,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49782 : Forces 13 101 10 [1,2,9,0,7,0,4,0,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100393 : Forces 13 101 11 [1,2,0,9,7,0,4,0,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step100394 : Forces 13 101 11 [1,2,10,9,7,0,4,0,0,8,6,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step100395 : Forces 13 101 11 [1,2,0,9,7,10,4,0,0,8,6,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step100396 : Forces 13 101 11 [1,2,0,9,7,0,4,10,0,8,6,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step253156 : Forces 13 101 13 [1,2,0,9,7,0,4,0,10,8,6,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step253157 : Forces 13 101 13 [1,2,12,9,7,0,4,0,10,8,6,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253158 : Forces 13 101 13 [1,2,0,9,7,12,4,0,10,8,6,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step253159 : Forces 13 101 13 [1,2,0,9,7,0,4,12,10,8,6,5] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step165799 : Forces 13 101 12 [1,2,0,9,7,0,4,0,10,8,6,5] [] Required := by
  refine splitGap ?_ step253156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253157⟩, True.intro⟩, True.intro⟩, step253158⟩, True.intro⟩, step253159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100397 : Forces 13 101 11 [1,2,0,9,7,0,4,0,10,8,6,5] [] Required := by
  refine advance 10 12 ?_ step165799
  decide +kernel

theorem step49783 : Forces 13 101 10 [1,2,0,9,7,0,4,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step100393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100394⟩, True.intro⟩, True.intro⟩, step100395⟩, True.intro⟩, step100396⟩, step100397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49784 : Forces 13 101 10 [1,2,0,0,7,9,4,0,0,8,6,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step100398 : Forces 13 101 11 [1,2,0,0,7,0,4,9,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step100399 : Forces 13 101 11 [1,2,10,0,7,0,4,9,0,8,6,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step253160 : Forces 13 101 13 [1,2,0,10,7,0,4,9,0,8,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step253161 : Forces 13 101 13 [1,2,12,10,7,0,4,9,0,8,6,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253162 : Forces 13 101 13 [1,2,0,10,7,12,4,9,0,8,6,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step253163 : Forces 13 101 13 [1,2,0,10,7,0,4,9,12,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step165800 : Forces 13 101 12 [1,2,0,10,7,0,4,9,0,8,6,5] [] Required := by
  refine splitGap ?_ step253160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253161⟩, True.intro⟩, True.intro⟩, step253162⟩, True.intro⟩, True.intro⟩, step253163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100400 : Forces 13 101 11 [1,2,0,10,7,0,4,9,0,8,6,5] [] Required := by
  refine advance 10 12 ?_ step165800
  decide +kernel

theorem step100401 : Forces 13 101 11 [1,2,0,0,7,10,4,9,0,8,6,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step100402 : Forces 13 101 11 [1,2,0,0,7,0,4,9,10,8,6,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step49785 : Forces 13 101 10 [1,2,0,0,7,0,4,9,0,8,6,5] [] Required := by
  refine splitGap ?_ step100398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100399⟩, step100400⟩, True.intro⟩, step100401⟩, True.intro⟩, True.intro⟩, step100402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100403 : Forces 13 101 11 [1,2,0,0,7,0,4,0,9,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step100404 : Forces 13 101 11 [1,2,10,0,7,0,4,0,9,8,6,5] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(833,p 0x264a0e3c73142908)] ?_
  decide +kernel

theorem step100405 : Forces 13 101 11 [1,2,0,10,7,0,4,0,9,8,6,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step100406 : Forces 13 101 11 [1,2,0,0,7,10,4,0,9,8,6,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step100407 : Forces 13 101 11 [1,2,0,0,7,0,4,10,9,8,6,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step49786 : Forces 13 101 10 [1,2,0,0,7,0,4,0,9,8,6,5] [] Required := by
  refine splitGap ?_ step100403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100404⟩, step100405⟩, True.intro⟩, step100406⟩, True.intro⟩, step100407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22045 : Forces 13 101 9 [1,2,0,0,7,0,4,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step49781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49782⟩, step49783⟩, True.intro⟩, step49784⟩, True.intro⟩, step49785⟩, step49786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10344 : Forces 13 101 8 [1,2,0,0,7,0,4,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step22039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22040⟩, step22041⟩, True.intro⟩, step22042⟩, True.intro⟩, step22043⟩, step22044⟩, step22045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10345 : Forces 13 101 8 [1,2,0,0,0,7,4,0,0,0,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step10346 : Forces 13 101 8 [1,2,0,0,0,0,4,7,0,0,6,5] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

end Pure13L101
