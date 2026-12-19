import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39079 : Forces 14 118 11 [1,6,0,8,0,0,4,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step74442 : Forces 14 118 12 [1,6,10,8,0,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4d11ca40c51852882942),(2,p 0xdb6529254941c89e3148),(2,p 0xd94a51321071e314a)] ?_
  decide +kernel

theorem step74443 : Forces 14 118 12 [1,6,10,8,11,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step121901 : Forces 14 118 13 [1,6,10,8,0,11,4,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step121902 : Forces 14 118 13 [1,6,10,8,12,11,4,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step121903 : Forces 14 118 13 [1,6,10,8,0,11,4,12,9,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step155019 : Forces 14 118 14 [1,6,10,8,0,11,4,0,9,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step155020 : Forces 14 118 14 [1,6,10,8,13,11,4,0,9,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step155021 : Forces 14 118 14 [1,6,10,8,0,11,4,13,9,12,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step155022 : Forces 14 118 14 [1,6,10,8,0,11,4,0,9,12,13,3,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step121904 : Forces 14 118 13 [1,6,10,8,0,11,4,0,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step155019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155020⟩, True.intro⟩, True.intro⟩, step155021⟩, True.intro⟩, True.intro⟩, step155022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121905 : Forces 14 118 13 [1,6,10,8,0,11,4,0,9,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74444 : Forces 14 118 12 [1,6,10,8,0,11,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step121901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121902⟩, True.intro⟩, True.intro⟩, step121903⟩, True.intro⟩, step121904⟩, step121905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74445 : Forces 14 118 12 [1,6,10,8,0,0,4,11,9,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step74446 : Forces 14 118 12 [1,6,10,8,0,0,4,0,9,11,0,3,2] [] Required := by
  refine priced 33 [(3,p 0x366ad435692a520e4cf1ca40a51852882942),(1,p 0x6ad64c941c89e2948),(1,p 0x6ad64c941c7962948)] ?_
  decide +kernel

theorem step74447 : Forces 14 118 12 [1,6,10,8,0,0,4,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39080 : Forces 14 118 11 [1,6,10,8,0,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step74442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74443⟩, step74444⟩, True.intro⟩, step74445⟩, True.intro⟩, step74446⟩, step74447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74448 : Forces 14 118 12 [1,6,0,8,10,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step74449 : Forces 14 118 12 [1,6,11,8,10,0,4,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step121906 : Forces 14 118 13 [1,6,0,8,10,11,4,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step121907 : Forces 14 118 13 [1,6,12,8,10,11,4,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step121908 : Forces 14 118 13 [1,6,0,8,10,11,4,12,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step121909 : Forces 14 118 13 [1,6,0,8,10,11,4,0,9,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step121910 : Forces 14 118 13 [1,6,0,8,10,11,4,0,9,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step74450 : Forces 14 118 12 [1,6,0,8,10,11,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step121906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121908⟩, True.intro⟩, step121909⟩, step121910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121911 : Forces 14 118 13 [1,6,0,8,10,0,4,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step121912 : Forces 14 118 13 [1,6,12,8,10,0,4,11,9,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step121913 : Forces 14 118 13 [1,6,0,8,10,12,4,11,9,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step121914 : Forces 14 118 13 [1,6,0,8,10,0,4,11,9,12,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step121915 : Forces 14 118 13 [1,6,0,8,10,0,4,11,9,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step74451 : Forces 14 118 12 [1,6,0,8,10,0,4,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step121911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121912⟩, True.intro⟩, True.intro⟩, step121913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121914⟩, step121915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74452 : Forces 14 118 12 [1,6,0,8,10,0,4,0,9,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step121916 : Forces 14 118 13 [1,6,0,8,10,0,4,0,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step121917 : Forces 14 118 13 [1,6,12,8,10,0,4,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step121918 : Forces 14 118 13 [1,6,0,8,10,12,4,0,9,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121919 : Forces 14 118 13 [1,6,0,8,10,0,4,12,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step121920 : Forces 14 118 13 [1,6,0,8,10,0,4,0,9,12,11,3,2] [] Required := by
  refine priced 10000 [(556,p 0x2e520e4c831439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step74453 : Forces 14 118 12 [1,6,0,8,10,0,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step121916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121917⟩, True.intro⟩, True.intro⟩, step121918⟩, True.intro⟩, step121919⟩, True.intro⟩, step121920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39081 : Forces 14 118 11 [1,6,0,8,10,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step74448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74449⟩, True.intro⟩, True.intro⟩, step74450⟩, True.intro⟩, step74451⟩, True.intro⟩, step74452⟩, step74453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74454 : Forces 14 118 12 [1,6,0,8,0,10,4,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step121921 : Forces 14 118 13 [1,6,11,8,0,10,4,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step121922 : Forces 14 118 13 [1,6,11,8,12,10,4,0,9,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step121923 : Forces 14 118 13 [1,6,11,8,0,10,4,12,9,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step155023 : Forces 14 118 14 [1,6,11,8,0,10,4,0,9,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step155024 : Forces 14 118 14 [1,6,11,8,13,10,4,0,9,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step155025 : Forces 14 118 14 [1,6,11,8,0,10,4,13,9,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step155026 : Forces 14 118 14 [1,6,11,8,0,10,4,0,9,12,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step121924 : Forces 14 118 13 [1,6,11,8,0,10,4,0,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step155023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155024⟩, True.intro⟩, True.intro⟩, step155025⟩, True.intro⟩, True.intro⟩, step155026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121925 : Forces 14 118 13 [1,6,11,8,0,10,4,0,9,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74455 : Forces 14 118 12 [1,6,11,8,0,10,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step121921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121922⟩, True.intro⟩, True.intro⟩, step121923⟩, True.intro⟩, step121924⟩, step121925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121926 : Forces 14 118 13 [1,6,0,8,11,10,4,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step121927 : Forces 14 118 13 [1,6,12,8,11,10,4,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step121928 : Forces 14 118 13 [1,6,0,8,11,10,4,12,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step121929 : Forces 14 118 13 [1,6,0,8,11,10,4,0,9,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step155027 : Forces 14 118 14 [1,6,0,8,11,10,4,0,9,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step155028 : Forces 14 118 14 [1,6,13,8,11,10,4,0,9,0,12,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step155029 : Forces 14 118 14 [1,6,0,8,11,10,4,13,9,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step155030 : Forces 14 118 14 [1,6,0,8,11,10,4,0,9,13,12,3,2] [] Required := by
  refine collision 4 7 9 11 25 ?_
  decide +kernel

theorem step121930 : Forces 14 118 13 [1,6,0,8,11,10,4,0,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step155027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155029⟩, True.intro⟩, step155030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74456 : Forces 14 118 12 [1,6,0,8,11,10,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step121926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121928⟩, True.intro⟩, step121929⟩, step121930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121931 : Forces 14 118 13 [1,6,0,8,0,10,4,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step121932 : Forces 14 118 13 [1,6,12,8,0,10,4,11,9,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step121933 : Forces 14 118 13 [1,6,0,8,12,10,4,11,9,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step121934 : Forces 14 118 13 [1,6,0,8,0,10,4,11,9,12,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x366ad435692239482c418820c2),(513,p 0x1b356a2239482c418820c2),(769,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step121935 : Forces 14 118 13 [1,6,0,8,0,10,4,11,9,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step74457 : Forces 14 118 12 [1,6,0,8,0,10,4,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step121931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121932⟩, True.intro⟩, step121933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121934⟩, step121935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121936 : Forces 14 118 13 [1,6,0,8,0,10,4,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step121937 : Forces 14 118 13 [1,6,12,8,0,10,4,0,9,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step121938 : Forces 14 118 13 [1,6,0,8,12,10,4,0,9,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step121939 : Forces 14 118 13 [1,6,0,8,0,10,4,12,9,11,0,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366ad435692239482c418820c2),(741,p 0x1b356a1e39482c418820c2),(370,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step121940 : Forces 14 118 13 [1,6,0,8,0,10,4,0,9,11,12,3,2] [] Required := by
  refine priced 10002 [(476,p 0x2a520e250622394824418820c2),(476,p 0x2a4a0e21061e394824418820c2),(238,p 0x26420e21061e394824418820c2),(477,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step74458 : Forces 14 118 12 [1,6,0,8,0,10,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step121936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121937⟩, True.intro⟩, step121938⟩, True.intro⟩, True.intro⟩, step121939⟩, True.intro⟩, True.intro⟩, step121940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74459 : Forces 14 118 12 [1,6,0,8,0,10,4,0,9,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step39082 : Forces 14 118 11 [1,6,0,8,0,10,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step74454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74455⟩, True.intro⟩, step74456⟩, True.intro⟩, True.intro⟩, step74457⟩, True.intro⟩, step74458⟩, step74459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74460 : Forces 14 118 12 [1,6,0,8,0,0,4,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step74461 : Forces 14 118 12 [1,6,11,8,0,0,4,10,9,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step74462 : Forces 14 118 12 [1,6,0,8,11,0,4,10,9,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step121941 : Forces 14 118 13 [1,6,0,8,0,11,4,10,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step121942 : Forces 14 118 13 [1,6,12,8,0,11,4,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step121943 : Forces 14 118 13 [1,6,0,8,12,11,4,10,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step121944 : Forces 14 118 13 [1,6,0,8,0,11,4,10,9,12,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x366ad435692239482c418820c2),(513,p 0x1b356a2239482c418820c2),(769,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step121945 : Forces 14 118 13 [1,6,0,8,0,11,4,10,9,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step74463 : Forces 14 118 12 [1,6,0,8,0,11,4,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step121941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121942⟩, True.intro⟩, step121943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121944⟩, step121945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74464 : Forces 14 118 12 [1,6,0,8,0,0,4,10,9,11,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a49a239482c518828c2),(1,p 0xd9ab50b5a499e31482c418820c2)] ?_
  decide +kernel

theorem step74465 : Forces 14 118 12 [1,6,0,8,0,0,4,10,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39083 : Forces 14 118 11 [1,6,0,8,0,0,4,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step74460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74461⟩, True.intro⟩, step74462⟩, step74463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74464⟩, step74465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39084 : Forces 14 118 11 [1,6,0,8,0,0,4,0,9,10,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step74466 : Forces 14 118 12 [1,6,0,8,0,0,4,0,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step74467 : Forces 14 118 12 [1,6,11,8,0,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 9998 [(588,p 0x1b35492a520e4cf1ca40a51852882942),(588,p 0x6ca52499283913452902946),(1177,p 0x529444841c7962948)] ?_
  decide +kernel

theorem step121946 : Forces 14 118 13 [1,6,0,8,11,0,4,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step121947 : Forces 14 118 13 [1,6,12,8,11,0,4,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step170857 : Forces 14 118 15 [1,6,0,8,11,12,4,0,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step170858 : Forces 14 118 15 [1,6,14,8,11,12,4,0,9,0,10,3,2] [] Required := by
  refine priced 8 [(1,p 0x366a924c941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step170859 : Forces 14 118 15 [1,6,0,8,11,12,4,14,9,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step170860 : Forces 14 118 15 [1,6,0,8,11,12,4,0,9,14,10,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step155031 : Forces 14 118 14 [1,6,0,8,11,12,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step170857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170859⟩, True.intro⟩, step170860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121948 : Forces 14 118 13 [1,6,0,8,11,12,4,0,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155031
  decide +kernel

theorem step170861 : Forces 14 118 15 [1,6,0,8,11,0,4,12,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step170862 : Forces 14 118 15 [1,6,14,8,11,0,4,12,9,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step170863 : Forces 14 118 15 [1,6,0,8,11,14,4,12,9,0,10,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step170864 : Forces 14 118 15 [1,6,0,8,11,0,4,12,9,14,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step155032 : Forces 14 118 14 [1,6,0,8,11,0,4,12,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step170861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170862⟩, True.intro⟩, True.intro⟩, step170863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121949 : Forces 14 118 13 [1,6,0,8,11,0,4,12,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155032
  decide +kernel

theorem step121950 : Forces 14 118 13 [1,6,0,8,11,0,4,0,9,12,10,3,2] [] Required := by
  refine priced 10000 [(556,p 0x2e520e4c831439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step74468 : Forces 14 118 12 [1,6,0,8,11,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step121946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121947⟩, True.intro⟩, True.intro⟩, step121948⟩, True.intro⟩, step121949⟩, True.intro⟩, step121950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74469 : Forces 14 118 12 [1,6,0,8,0,11,4,0,9,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step74470 : Forces 14 118 12 [1,6,0,8,0,0,4,11,9,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step74471 : Forces 14 118 12 [1,6,0,8,0,0,4,0,9,11,10,3,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c9a239482c518828c2),(357,p 0x4c941c89e294824418820c2),(358,p 0x4c941c89e294824318818c2)] ?_
  decide +kernel

theorem step39085 : Forces 14 118 11 [1,6,0,8,0,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step74466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74467⟩, True.intro⟩, step74468⟩, step74469⟩, True.intro⟩, step74470⟩, True.intro⟩, step74471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21033 : Forces 14 118 10 [1,6,0,8,0,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step39079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39080⟩, True.intro⟩, step39081⟩, step39082⟩, True.intro⟩, step39083⟩, True.intro⟩, step39084⟩, step39085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39086 : Forces 14 118 11 [1,6,0,8,0,0,4,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step39087 : Forces 14 118 11 [1,6,10,8,0,0,4,0,0,9,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a8caa520e4cf1ca40a51852882942),(1,p 0x1b356a2aa9283913c62902946),(1,p 0x1b356a2aa9283913c52902946),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step39088 : Forces 14 118 11 [1,6,0,8,10,0,4,0,0,9,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8daa520e4c831441882c518828c2),(2,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c418820c2)] ?_
  decide +kernel

theorem step74472 : Forces 14 118 12 [1,6,0,8,0,10,4,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step121951 : Forces 14 118 13 [1,6,11,8,0,10,4,0,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step121952 : Forces 14 118 13 [1,6,11,8,12,10,4,0,0,9,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step121953 : Forces 14 118 13 [1,6,11,8,0,10,4,12,0,9,0,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step155033 : Forces 14 118 14 [1,6,11,8,0,10,4,0,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step155034 : Forces 14 118 14 [1,6,11,8,13,10,4,0,12,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step155035 : Forces 14 118 14 [1,6,11,8,0,10,4,13,12,9,0,3,2] [] Required := by
  refine collision 1 4 7 9 25 ?_
  decide +kernel

theorem step155036 : Forces 14 118 14 [1,6,11,8,0,10,4,0,12,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step121954 : Forces 14 118 13 [1,6,11,8,0,10,4,0,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step155033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155034⟩, True.intro⟩, True.intro⟩, step155035⟩, True.intro⟩, True.intro⟩, step155036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121955 : Forces 14 118 13 [1,6,11,8,0,10,4,0,0,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74473 : Forces 14 118 12 [1,6,11,8,0,10,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step121951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121952⟩, True.intro⟩, True.intro⟩, step121953⟩, step121954⟩, True.intro⟩, step121955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74474 : Forces 14 118 12 [1,6,0,8,11,10,4,0,0,9,0,3,2] [] Required := by
  refine priced 9999 [(193,p 0x366ad46d52907128308414420834518828c2),(290,p 0x1b356a36a948389418420a34518828c2),(193,p 0x1b356a36a948389418420a2c418820c2),(49,p 0xd9ab51b54941c420c2c418820c2),(531,p 0xd9ab51554941c420c24418820c2),(48,p 0xd9ab5154c941c420c24418820c2)] ?_
  decide +kernel

theorem step74475 : Forces 14 118 12 [1,6,0,8,0,10,4,11,0,9,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step121956 : Forces 14 118 13 [1,6,0,8,0,10,4,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step121957 : Forces 14 118 13 [1,6,12,8,0,10,4,0,11,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step121958 : Forces 14 118 13 [1,6,0,8,12,10,4,0,11,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step121959 : Forces 14 118 13 [1,6,0,8,0,10,4,12,11,9,0,3,2] [] Required := by
  refine priced 9997 [(370,p 0x366ad435692239482c418820c2),(741,p 0x1b356a1e39482c418820c2),(370,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step121960 : Forces 14 118 13 [1,6,0,8,0,10,4,0,11,9,12,3,2] [] Required := by
  refine priced 10002 [(476,p 0x2a520e250622394824418820c2),(476,p 0x2a4a0e21061e394824418820c2),(238,p 0x26420e21061e394824418820c2),(477,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step74476 : Forces 14 118 12 [1,6,0,8,0,10,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step121956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121957⟩, True.intro⟩, step121958⟩, True.intro⟩, True.intro⟩, step121959⟩, True.intro⟩, True.intro⟩, step121960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74477 : Forces 14 118 12 [1,6,0,8,0,10,4,0,0,9,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step39089 : Forces 14 118 11 [1,6,0,8,0,10,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step74472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74473⟩, True.intro⟩, step74474⟩, True.intro⟩, True.intro⟩, step74475⟩, step74476⟩, True.intro⟩, step74477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74478 : Forces 14 118 12 [1,6,0,8,0,0,4,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step74479 : Forces 14 118 12 [1,6,11,8,0,0,4,10,0,9,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x366ad454a4a0524e4cf18a40a51852882942),(334,p 0xd9ab51529281493933c62902946),(333,p 0xd9ab51529281493913c62902946),(667,p 0xd9ab51529281293913c52902946)] ?_
  decide +kernel

theorem step121961 : Forces 14 118 13 [1,6,0,8,11,0,4,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step121962 : Forces 14 118 13 [1,6,12,8,11,0,4,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step121963 : Forces 14 118 13 [1,6,0,8,11,12,4,10,0,9,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x6cd5a8d94940a49c4a4c2c418820c2),(513,p 0x6cd5a8a94940a49c4a4c2c418820c2),(769,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step121964 : Forces 14 118 13 [1,6,0,8,11,0,4,10,12,9,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step155037 : Forces 14 118 14 [1,6,0,8,11,0,4,10,0,9,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155038 : Forces 14 118 14 [1,6,13,8,11,0,4,10,0,9,12,3,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step155039 : Forces 14 118 14 [1,6,0,8,11,13,4,10,0,9,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step155040 : Forces 14 118 14 [1,6,0,8,11,0,4,10,13,9,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step121965 : Forces 14 118 13 [1,6,0,8,11,0,4,10,0,9,12,3,2] [] Required := by
  refine splitGap ?_ step155037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155038⟩, True.intro⟩, True.intro⟩, step155039⟩, True.intro⟩, True.intro⟩, step155040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74480 : Forces 14 118 12 [1,6,0,8,11,0,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step121961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121962⟩, True.intro⟩, True.intro⟩, step121963⟩, True.intro⟩, True.intro⟩, step121964⟩, True.intro⟩, step121965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74481 : Forces 14 118 12 [1,6,0,8,0,11,4,10,0,9,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step74482 : Forces 14 118 12 [1,6,0,8,0,0,4,10,11,9,0,3,2] [] Required := by
  refine priced 5000 [(326,p 0xd9ab50d5a49a239482c518828c2),(109,p 0xd9ab50b5a49a239482c418820c2),(217,p 0x6cd5a889e294824418820c2)] ?_
  decide +kernel

theorem step74483 : Forces 14 118 12 [1,6,0,8,0,0,4,10,0,9,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39090 : Forces 14 118 11 [1,6,0,8,0,0,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step74478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74479⟩, True.intro⟩, step74480⟩, step74481⟩, True.intro⟩, True.intro⟩, step74482⟩, True.intro⟩, step74483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39091 : Forces 14 118 11 [1,6,0,8,0,0,4,0,10,9,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step39092 : Forces 14 118 11 [1,6,0,8,0,0,4,0,0,9,10,3,2] [] Required := by
  refine priced 10001 [(278,p 0x1b54a41c8a239482c518828c2),(555,p 0x1b54a41c8a239482c418820c2),(556,p 0x154c941c89e294824418820c2),(278,p 0x26890838f2c529018c6)] ?_
  decide +kernel

theorem step21034 : Forces 14 118 10 [1,6,0,8,0,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step39086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39087⟩, True.intro⟩, step39088⟩, step39089⟩, True.intro⟩, step39090⟩, step39091⟩, True.intro⟩, step39092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39093 : Forces 14 118 11 [1,6,0,8,0,0,4,0,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step39094 : Forces 14 118 11 [1,6,10,8,0,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 10001 [(526,p 0x36aa64a0e44f14a40a51852882942),(1053,p 0xdaa992838f3452902946),(1053,p 0x5d34c841c7962948)] ?_
  decide +kernel

theorem step74484 : Forces 14 118 12 [1,6,0,8,10,0,4,0,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step74485 : Forces 14 118 12 [1,6,11,8,10,0,4,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step74486 : Forces 14 118 12 [1,6,0,8,10,11,4,0,0,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0xdb6a928389418420a2c518828c2),(1,p 0x55344841c18c6)] ?_
  decide +kernel

theorem step74487 : Forces 14 118 12 [1,6,0,8,10,0,4,11,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step155041 : Forces 14 118 14 [1,6,0,8,10,0,4,0,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step155042 : Forces 14 118 14 [1,6,13,8,10,0,4,0,11,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step155043 : Forces 14 118 14 [1,6,0,8,10,13,4,0,11,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x3662924c941c420c2c418820c2),(2,p 0x529444841c18c6)] ?_
  decide +kernel

theorem step179357 : Forces 14 118 16 [1,6,0,8,10,0,4,13,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step184179 : Forces 14 118 17 [1,6,15,8,10,0,4,13,11,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c99062873103186),(2,p 0x6ca52452904473143188),(2,p 0x294a1e318a)] ?_
  decide +kernel

theorem step184180 : Forces 14 118 17 [1,6,15,8,10,16,4,13,11,0,9,3,2] [] Required := by
  refine collision 2 5 5 8 33 ?_
  decide +kernel

theorem step184181 : Forces 14 118 17 [1,6,15,8,10,0,4,13,11,16,9,3,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step179358 : Forces 14 118 16 [1,6,15,8,10,0,4,13,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step184179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179359 : Forces 14 118 16 [1,6,0,8,10,15,4,13,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step179360 : Forces 14 118 16 [1,6,0,8,10,0,4,13,11,15,9,3,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step170865 : Forces 14 118 15 [1,6,0,8,10,0,4,13,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step179357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179358⟩, True.intro⟩, True.intro⟩, step179359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155044 : Forces 14 118 14 [1,6,0,8,10,0,4,13,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170865
  decide +kernel

theorem step155045 : Forces 14 118 14 [1,6,0,8,10,0,4,0,11,13,9,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step121966 : Forces 14 118 13 [1,6,0,8,10,0,4,0,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step155041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155042⟩, True.intro⟩, True.intro⟩, step155043⟩, True.intro⟩, step155044⟩, True.intro⟩, step155045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74488 : Forces 14 118 12 [1,6,0,8,10,0,4,0,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step121966
  decide +kernel

theorem step74489 : Forces 14 118 12 [1,6,0,8,10,0,4,0,0,11,9,3,2] [] Required := by
  refine priced 10 [(1,p 0xdaa520e44831439882c518828c2),(1,p 0x26890838731818c6)] ?_
  decide +kernel

theorem step39095 : Forces 14 118 11 [1,6,0,8,10,0,4,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step74484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74485⟩, True.intro⟩, True.intro⟩, step74486⟩, True.intro⟩, step74487⟩, step74488⟩, step74489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39096 : Forces 14 118 11 [1,6,0,8,0,10,4,0,0,0,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step39097 : Forces 14 118 11 [1,6,0,8,0,0,4,10,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step74490 : Forces 14 118 12 [1,6,0,8,0,0,4,0,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step74491 : Forces 14 118 12 [1,6,11,8,0,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 9998 [(588,p 0x1b35492a520e4cf1ca40a51852882942),(588,p 0x6ca52499283913452902946),(1177,p 0x529444841c7962948)] ?_
  decide +kernel

theorem step155046 : Forces 14 118 14 [1,6,0,8,11,0,4,0,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step155047 : Forces 14 118 14 [1,6,13,8,11,0,4,0,10,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step179361 : Forces 14 118 16 [1,6,0,8,11,13,4,0,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step179362 : Forces 14 118 16 [1,6,15,8,11,13,4,0,10,0,9,3,2] [] Required := by
  refine priced 7 [(1,p 0x3662924c941c420c)] ?_
  decide +kernel

theorem step179363 : Forces 14 118 16 [1,6,0,8,11,13,4,15,10,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step179364 : Forces 14 118 16 [1,6,0,8,11,13,4,0,10,15,9,3,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step170866 : Forces 14 118 15 [1,6,0,8,11,13,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step179361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179363⟩, True.intro⟩, step179364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155048 : Forces 14 118 14 [1,6,0,8,11,13,4,0,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170866
  decide +kernel

theorem step179365 : Forces 14 118 16 [1,6,0,8,11,0,4,13,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step179366 : Forces 14 118 16 [1,6,15,8,11,0,4,13,10,0,9,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step179367 : Forces 14 118 16 [1,6,0,8,11,15,4,13,10,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step179368 : Forces 14 118 16 [1,6,0,8,11,0,4,13,10,15,9,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step170867 : Forces 14 118 15 [1,6,0,8,11,0,4,13,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step179365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179366⟩, True.intro⟩, True.intro⟩, step179367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155049 : Forces 14 118 14 [1,6,0,8,11,0,4,13,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170867
  decide +kernel

theorem step155050 : Forces 14 118 14 [1,6,0,8,11,0,4,0,10,13,9,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step121967 : Forces 14 118 13 [1,6,0,8,11,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step155046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155047⟩, True.intro⟩, True.intro⟩, step155048⟩, True.intro⟩, step155049⟩, True.intro⟩, step155050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74492 : Forces 14 118 12 [1,6,0,8,11,0,4,0,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step121967
  decide +kernel

theorem step74493 : Forces 14 118 12 [1,6,0,8,0,11,4,0,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a10840529418c6)] ?_
  decide +kernel

theorem step74494 : Forces 14 118 12 [1,6,0,8,0,0,4,11,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step74495 : Forces 14 118 12 [1,6,0,8,0,0,4,0,10,11,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c9a239482c518828c2),(357,p 0x4c941c89e294824418820c2),(358,p 0x4c941c89e294824318818c2)] ?_
  decide +kernel

theorem step39098 : Forces 14 118 11 [1,6,0,8,0,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step74490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74491⟩, True.intro⟩, step74492⟩, step74493⟩, True.intro⟩, step74494⟩, True.intro⟩, step74495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39099 : Forces 14 118 11 [1,6,0,8,0,0,4,0,0,10,9,3,2] [] Required := by
  refine priced 10001 [(278,p 0x1b54a41c8a239482c518828c2),(555,p 0x1b54a41c8a239482c418820c2),(556,p 0x154c941c89e294824418820c2),(278,p 0x26890838f2c529018c6)] ?_
  decide +kernel

theorem step21035 : Forces 14 118 10 [1,6,0,8,0,0,4,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step39093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39094⟩, True.intro⟩, step39095⟩, step39096⟩, True.intro⟩, step39097⟩, step39098⟩, step39099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21036 : Forces 14 118 10 [1,6,0,0,8,0,4,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
