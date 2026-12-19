import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6466 : Forces 15 137 11 [1,3,0,0,0,8,9,0,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c4a0c44f34518828c2),(2,p 0x3a73165d754941c420c3cd24418820c2),(2,p 0x398c2aaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step15111 : Forces 15 137 12 [1,3,10,0,0,8,9,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e25062278c41852082902),(2,p 0x1d398b2ebaa4a0e21061e68841842082102),(2,p 0x1cc61555321071a2108)] ?_
  decide +kernel

theorem step15112 : Forces 15 137 12 [1,3,10,11,0,8,9,0,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d65729071283111ca40c51852882942),(1,p 0x1d398b2ebaa4a0e21061e3148)] ?_
  decide +kernel

theorem step15113 : Forces 15 137 12 [1,3,10,0,11,8,9,0,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0xe9cc59d657290712830841478c41862083102),(357,p 0x74e62cbae992838841858841842082102),(715,p 0x74e62cbae990838841858841842082102),(1785,p 0xaa64210)] ?_
  decide +kernel

theorem step15114 : Forces 15 137 12 [1,3,10,0,0,8,9,11,0,0,6,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0xe9cc59d5cb4a0524e25262278c41852082902),(909,p 0x74e62cbae4a5025271e58841842082102),(454,p 0x18c6172529162108),(909,p 0x5494a4294a)] ?_
  decide +kernel

theorem step15115 : Forces 15 137 12 [1,3,10,0,0,8,9,0,11,0,6,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0xe9cc59d39492e5a0e29062678e41862083102),(833,p 0xe9cc5972d49264a0e21061e58841842082102),(417,p 0x14a508420294a)] ?_
  decide +kernel

theorem step15116 : Forces 15 137 12 [1,3,10,0,0,8,9,0,0,11,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step15117 : Forces 15 137 12 [1,3,10,0,0,8,9,0,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step6467 : Forces 15 137 11 [1,3,10,0,0,8,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15112⟩, step15113⟩, True.intro⟩, True.intro⟩, step15114⟩, step15115⟩, step15116⟩, True.intro⟩, step15117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6468 : Forces 15 137 11 [1,3,0,10,0,8,9,0,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3acae520e250622394834518828c2),(1,p 0x1d398b2ebaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step15118 : Forces 15 137 12 [1,3,0,0,10,8,9,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e250610828f34518828c2),(2,p 0xe9cc5975d5250710830d24418820c2),(2,p 0xe630aaa99083891c318818c2)] ?_
  decide +kernel

theorem step26857 : Forces 15 137 13 [1,3,11,0,10,8,9,0,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d657290712830841478c41852082902),(2,p 0x74e62cbaea92838841868841842082102),(2,p 0x73185554c841c2108)] ?_
  decide +kernel

theorem step26858 : Forces 15 137 13 [1,3,11,12,10,8,9,0,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step34253 : Forces 15 137 14 [1,3,11,0,10,8,9,12,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34254 : Forces 15 137 14 [1,3,11,13,10,8,9,12,0,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step41858 : Forces 15 137 17 [1,3,11,0,10,8,9,12,13,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41859 : Forces 15 137 17 [1,3,11,16,10,8,9,12,13,0,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 34 ?_
  decide +kernel

theorem step41860 : Forces 15 137 17 [1,3,11,0,10,8,9,12,13,16,6,0,5,2] [] Required := by
  refine collision 5 8 8 10 29 ?_
  decide +kernel

theorem step41861 : Forces 15 137 17 [1,3,11,0,10,8,9,12,13,0,6,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step40160 : Forces 15 137 16 [1,3,11,0,10,8,9,12,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41860⟩, True.intro⟩, step41861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38114 : Forces 15 137 15 [1,3,11,0,10,8,9,12,13,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40160
  decide +kernel

theorem step34255 : Forces 15 137 14 [1,3,11,0,10,8,9,12,13,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38114
  decide +kernel

theorem step34256 : Forces 15 137 14 [1,3,11,0,10,8,9,12,0,13,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step34257 : Forces 15 137 14 [1,3,11,0,10,8,9,12,0,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step26859 : Forces 15 137 13 [1,3,11,0,10,8,9,12,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34255⟩, step34256⟩, True.intro⟩, step34257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34258 : Forces 15 137 14 [1,3,11,0,10,8,9,0,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34259 : Forces 15 137 14 [1,3,11,13,10,8,9,0,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step41862 : Forces 15 137 17 [1,3,11,0,10,8,9,13,12,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41863 : Forces 15 137 17 [1,3,11,16,10,8,9,13,12,0,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 34 ?_
  decide +kernel

theorem step41864 : Forces 15 137 17 [1,3,11,0,10,8,9,13,12,16,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step41865 : Forces 15 137 17 [1,3,11,0,10,8,9,13,12,0,6,16,5,2] [] Required := by
  refine collision 4 7 10 13 27 ?_
  decide +kernel

theorem step40161 : Forces 15 137 16 [1,3,11,0,10,8,9,13,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41864⟩, True.intro⟩, step41865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38115 : Forces 15 137 15 [1,3,11,0,10,8,9,13,12,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40161
  decide +kernel

theorem step34260 : Forces 15 137 14 [1,3,11,0,10,8,9,13,12,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38115
  decide +kernel

theorem step34261 : Forces 15 137 14 [1,3,11,0,10,8,9,0,12,13,6,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step34262 : Forces 15 137 14 [1,3,11,0,10,8,9,0,12,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step26860 : Forces 15 137 13 [1,3,11,0,10,8,9,0,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34260⟩, True.intro⟩, step34261⟩, True.intro⟩, step34262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26861 : Forces 15 137 13 [1,3,11,0,10,8,9,0,0,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26862 : Forces 15 137 13 [1,3,11,0,10,8,9,0,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step15119 : Forces 15 137 12 [1,3,11,0,10,8,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26859⟩, step26860⟩, step26861⟩, True.intro⟩, step26862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15120 : Forces 15 137 12 [1,3,0,11,10,8,9,0,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62cebab96838a4184a0a34618830c2),(91,p 0x74e62ceb2b9683894184a0a34618830c2),(91,p 0x74e62ceb2b948389418420a34518828c2),(363,p 0x74e62ceaeb928389418420a2c518828c2),(91,p 0x3a73165d754941c420c24418820c2),(273,p 0x3a73165d74c941c420c24418820c2),(91,p 0x3a73165d74c941c420c24318818c2)] ?_
  decide +kernel

theorem step26863 : Forces 15 137 13 [1,3,0,0,10,8,9,11,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e62ceb25a50292712930f34518828c2),(2,p 0x3a73165d7292812938d24418820c2),(2,p 0x398c2aa9294091c318818c2)] ?_
  decide +kernel

theorem step34263 : Forces 15 137 14 [1,3,12,0,10,8,9,11,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34264 : Forces 15 137 14 [1,3,12,13,10,8,9,11,0,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step38116 : Forces 15 137 15 [1,3,12,0,10,8,9,11,13,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38117 : Forces 15 137 15 [1,3,12,14,10,8,9,11,13,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step38118 : Forces 15 137 15 [1,3,12,0,10,8,9,11,13,14,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step38119 : Forces 15 137 15 [1,3,12,0,10,8,9,11,13,0,6,14,5,2] [] Required := by
  refine collision 4 7 10 14 27 ?_
  decide +kernel

theorem step34265 : Forces 15 137 14 [1,3,12,0,10,8,9,11,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38118⟩, True.intro⟩, step38119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34266 : Forces 15 137 14 [1,3,12,0,10,8,9,11,0,13,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step34267 : Forces 15 137 14 [1,3,12,0,10,8,9,11,0,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step26864 : Forces 15 137 13 [1,3,12,0,10,8,9,11,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34265⟩, step34266⟩, True.intro⟩, step34267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26865 : Forces 15 137 13 [1,3,0,12,10,8,9,11,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x3a731675d2d2816938a4984a4a34618830c2),(91,p 0x3a73167592d281693894984a4a34618830c2),(91,p 0x1d398b3ac96940a49c4a4c34518828c2),(363,p 0x1d398b3ab96940949c4a4c2c518828c2),(91,p 0xe9cc5975ca4a04a4e24418820c2),(273,p 0xe9cc5975c94a04a4e24418820c2),(91,p 0xe9cc5975c94a04a4e24318818c2)] ?_
  decide +kernel

theorem step34268 : Forces 15 137 14 [1,3,0,0,10,8,9,11,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step34269 : Forces 15 137 14 [1,3,13,0,10,8,9,11,12,0,6,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step34270 : Forces 15 137 14 [1,3,0,13,10,8,9,11,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step34271 : Forces 15 137 14 [1,3,0,0,10,8,9,11,12,13,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c48f34518828c2),(2,p 0xe9cc58d24418820c2),(2,p 0x1cc6091c318818c2)] ?_
  decide +kernel

theorem step34272 : Forces 15 137 14 [1,3,0,0,10,8,9,11,12,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step26866 : Forces 15 137 13 [1,3,0,0,10,8,9,11,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34269⟩, step34270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34271⟩, True.intro⟩, step34272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26867 : Forces 15 137 13 [1,3,0,0,10,8,9,11,0,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26868 : Forces 15 137 13 [1,3,0,0,10,8,9,11,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step15121 : Forces 15 137 12 [1,3,0,0,10,8,9,11,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26864⟩, step26865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26866⟩, step26867⟩, True.intro⟩, step26868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26869 : Forces 15 137 13 [1,3,0,0,10,8,9,0,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34273 : Forces 15 137 14 [1,3,12,0,10,8,9,0,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34274 : Forces 15 137 14 [1,3,12,13,10,8,9,0,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step38120 : Forces 15 137 15 [1,3,12,0,10,8,9,13,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38121 : Forces 15 137 15 [1,3,12,14,10,8,9,13,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step38122 : Forces 15 137 15 [1,3,12,0,10,8,9,13,11,14,6,0,5,2] [] Required := by
  refine priced 10005 [(758,p 0x1d398b1cc50e62478c41862083102),(151,p 0x74e62c2108)] ?_
  decide +kernel

theorem step38123 : Forces 15 137 15 [1,3,12,0,10,8,9,13,11,0,6,14,5,2] [] Required := by
  refine collision 4 7 10 14 27 ?_
  decide +kernel

theorem step34275 : Forces 15 137 14 [1,3,12,0,10,8,9,13,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38122⟩, True.intro⟩, step38123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34276 : Forces 15 137 14 [1,3,12,0,10,8,9,0,11,13,6,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step34277 : Forces 15 137 14 [1,3,12,0,10,8,9,0,11,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step26870 : Forces 15 137 13 [1,3,12,0,10,8,9,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34275⟩, True.intro⟩, step34276⟩, True.intro⟩, step34277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26871 : Forces 15 137 13 [1,3,0,12,10,8,9,0,11,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step34278 : Forces 15 137 14 [1,3,0,0,10,8,9,12,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step34279 : Forces 15 137 14 [1,3,13,0,10,8,9,12,11,0,6,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step34280 : Forces 15 137 14 [1,3,0,13,10,8,9,12,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step34281 : Forces 15 137 14 [1,3,0,0,10,8,9,12,11,13,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c48f34518828c2),(2,p 0xe9cc58d24418820c2),(2,p 0x1cc6091c318818c2)] ?_
  decide +kernel

theorem step34282 : Forces 15 137 14 [1,3,0,0,10,8,9,12,11,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step26872 : Forces 15 137 13 [1,3,0,0,10,8,9,12,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34279⟩, step34280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34281⟩, True.intro⟩, step34282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26873 : Forces 15 137 13 [1,3,0,0,10,8,9,0,11,12,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step26874 : Forces 15 137 13 [1,3,0,0,10,8,9,0,11,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step15122 : Forces 15 137 12 [1,3,0,0,10,8,9,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26870⟩, step26871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26872⟩, True.intro⟩, step26873⟩, True.intro⟩, step26874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15123 : Forces 15 137 12 [1,3,0,0,10,8,9,0,0,11,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step15124 : Forces 15 137 12 [1,3,0,0,10,8,9,0,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step6469 : Forces 15 137 11 [1,3,0,0,10,8,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15119⟩, step15120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15121⟩, step15122⟩, step15123⟩, True.intro⟩, step15124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15125 : Forces 15 137 12 [1,3,0,0,0,8,9,10,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c4a4c44f34518828c2),(2,p 0xe9cc5975ca4a04a4e3cd24418820c2),(2,p 0xe630aaa4a503491c318818c2)] ?_
  decide +kernel

theorem step26875 : Forces 15 137 13 [1,3,11,0,0,8,9,10,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0524e25262278c41852082902),(2,p 0x74e62cbae525025271e68841842082102),(2,p 0x731855525281a2108)] ?_
  decide +kernel

theorem step26876 : Forces 15 137 13 [1,3,11,12,0,8,9,10,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step34283 : Forces 15 137 14 [1,3,11,0,12,8,9,10,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34284 : Forces 15 137 14 [1,3,11,13,12,8,9,10,0,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step41866 : Forces 15 137 17 [1,3,11,0,12,8,9,10,13,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41867 : Forces 15 137 17 [1,3,11,16,12,8,9,10,13,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step41868 : Forces 15 137 17 [1,3,11,0,12,8,9,10,13,16,6,0,5,2] [] Required := by
  refine collision 4 7 8 10 29 ?_
  decide +kernel

theorem step41869 : Forces 15 137 17 [1,3,11,0,12,8,9,10,13,0,6,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step40162 : Forces 15 137 16 [1,3,11,0,12,8,9,10,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41868⟩, True.intro⟩, step41869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38124 : Forces 15 137 15 [1,3,11,0,12,8,9,10,13,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40162
  decide +kernel

theorem step34285 : Forces 15 137 14 [1,3,11,0,12,8,9,10,13,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38124
  decide +kernel

theorem step34286 : Forces 15 137 14 [1,3,11,0,12,8,9,10,0,13,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step34287 : Forces 15 137 14 [1,3,11,0,12,8,9,10,0,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step26877 : Forces 15 137 13 [1,3,11,0,12,8,9,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34285⟩, step34286⟩, True.intro⟩, step34287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26878 : Forces 15 137 13 [1,3,11,0,0,8,9,10,12,0,6,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x74e62ce98a48b5205a8e29462678c41862083102),(2,p 0x1d398b2e5a9229482268841842082102),(3,p 0x1d398b2e5a9229481e58841842082102),(2,p 0xa528294a)] ?_
  decide +kernel

theorem step26879 : Forces 15 137 13 [1,3,11,0,0,8,9,10,0,12,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step26880 : Forces 15 137 13 [1,3,11,0,0,8,9,10,0,0,6,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step15126 : Forces 15 137 12 [1,3,11,0,0,8,9,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26876⟩, step26877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26878⟩, step26879⟩, True.intro⟩, step26880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15127 : Forces 15 137 12 [1,3,0,11,0,8,9,10,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d64b4a0524e252622394834518828c2),(1,p 0x74e62cbae525025271e314824418820c2)] ?_
  decide +kernel

theorem step15128 : Forces 15 137 12 [1,3,0,0,11,8,9,10,0,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step15129 : Forces 15 137 12 [1,3,0,0,0,8,9,10,11,0,6,0,5,2] [] Required := by
  refine priced 10004 [(286,p 0xe9cc59d314916a40b51c528c4cf34518828c2),(285,p 0x3a731664b5245a9044d24418820c2),(858,p 0x3a73165cb52452903cd24418820c2),(285,p 0x529418c6)] ?_
  decide +kernel

theorem step15130 : Forces 15 137 12 [1,3,0,0,0,8,9,10,0,11,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step15131 : Forces 15 137 12 [1,3,0,0,0,8,9,10,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step6470 : Forces 15 137 11 [1,3,0,0,0,8,9,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15126⟩, step15127⟩, step15128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15129⟩, step15130⟩, True.intro⟩, step15131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15132 : Forces 15 137 12 [1,3,0,0,0,8,9,0,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step26881 : Forces 15 137 13 [1,3,11,0,0,8,9,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e25062278c41852082902),(2,p 0xe9cc5972d492a4a0e21061e68841842082102),(2,p 0xe630a94a49321071a2108)] ?_
  decide +kernel

theorem step26882 : Forces 15 137 13 [1,3,11,12,0,8,9,0,10,0,6,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x74e62ce9ca4972d071483131ca40e51872883942),(1087,p 0xe9cc5972d492a4a0e21061e3148),(218,p 0x74c62cb96a49321071e2948)] ?_
  decide +kernel

theorem step34288 : Forces 15 137 14 [1,3,11,0,12,8,9,0,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34289 : Forces 15 137 14 [1,3,11,13,12,8,9,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step41870 : Forces 15 137 17 [1,3,11,0,12,8,9,13,10,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41871 : Forces 15 137 17 [1,3,11,16,12,8,9,13,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step41872 : Forces 15 137 17 [1,3,11,0,12,8,9,13,10,16,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step41873 : Forces 15 137 17 [1,3,11,0,12,8,9,13,10,0,6,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step40163 : Forces 15 137 16 [1,3,11,0,12,8,9,13,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41872⟩, True.intro⟩, step41873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38125 : Forces 15 137 15 [1,3,11,0,12,8,9,13,10,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40163
  decide +kernel

theorem step34290 : Forces 15 137 14 [1,3,11,0,12,8,9,13,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38125
  decide +kernel

theorem step34291 : Forces 15 137 14 [1,3,11,0,12,8,9,0,10,13,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step34292 : Forces 15 137 14 [1,3,11,0,12,8,9,0,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step26883 : Forces 15 137 13 [1,3,11,0,12,8,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34290⟩, True.intro⟩, step34291⟩, True.intro⟩, step34292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26884 : Forces 15 137 13 [1,3,11,0,0,8,9,12,10,0,6,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step26885 : Forces 15 137 13 [1,3,11,0,0,8,9,0,10,12,6,0,5,2] [] Required := by
  refine priced 10002 [(472,p 0x74e62c731439892e5a0e29062678c41862083102),(94,p 0x74e62c731439892e520e29062278c41862083102),(189,p 0x3a7316358a2a4a0e21061e68841842082102),(94,p 0x1d398b2a4a0e21061e68841842082102),(189,p 0x1d398b2a4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step26886 : Forces 15 137 13 [1,3,11,0,0,8,9,0,10,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step15133 : Forces 15 137 12 [1,3,11,0,0,8,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26882⟩, step26883⟩, True.intro⟩, True.intro⟩, step26884⟩, True.intro⟩, step26885⟩, True.intro⟩, step26886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15134 : Forces 15 137 12 [1,3,0,11,0,8,9,0,10,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e250622394834518828c2),(1,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step26887 : Forces 15 137 13 [1,3,0,0,11,8,9,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34293 : Forces 15 137 14 [1,3,12,0,11,8,9,0,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34294 : Forces 15 137 14 [1,3,12,13,11,8,9,0,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step38126 : Forces 15 137 15 [1,3,12,0,11,8,9,13,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38127 : Forces 15 137 15 [1,3,12,14,11,8,9,13,10,0,6,0,5,2] [] Required := by
  refine collision 1 5 5 9 40 ?_
  decide +kernel

theorem step38128 : Forces 15 137 15 [1,3,12,0,11,8,9,13,10,14,6,0,5,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step38129 : Forces 15 137 15 [1,3,12,0,11,8,9,13,10,0,6,14,5,2] [] Required := by
  refine collision 4 6 11 13 19 ?_
  decide +kernel

theorem step34295 : Forces 15 137 14 [1,3,12,0,11,8,9,13,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38128⟩, True.intro⟩, step38129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34296 : Forces 15 137 14 [1,3,12,0,11,8,9,0,10,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34297 : Forces 15 137 14 [1,3,12,0,11,8,9,0,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step26888 : Forces 15 137 13 [1,3,12,0,11,8,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34295⟩, True.intro⟩, step34296⟩, True.intro⟩, step34297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26889 : Forces 15 137 13 [1,3,0,12,11,8,9,0,10,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step34298 : Forces 15 137 14 [1,3,0,0,11,8,9,12,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step34299 : Forces 15 137 14 [1,3,13,0,11,8,9,12,10,0,6,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step34300 : Forces 15 137 14 [1,3,0,13,11,8,9,12,10,0,6,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step34301 : Forces 15 137 14 [1,3,0,0,11,8,9,12,10,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34302 : Forces 15 137 14 [1,3,0,0,11,8,9,12,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step26890 : Forces 15 137 13 [1,3,0,0,11,8,9,12,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34299⟩, step34300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34301⟩, True.intro⟩, step34302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26891 : Forces 15 137 13 [1,3,0,0,11,8,9,0,10,12,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step26892 : Forces 15 137 13 [1,3,0,0,11,8,9,0,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step15135 : Forces 15 137 12 [1,3,0,0,11,8,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26888⟩, step26889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26890⟩, True.intro⟩, step26891⟩, True.intro⟩, step26892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15136 : Forces 15 137 12 [1,3,0,0,0,8,9,11,10,0,6,0,5,2] [] Required := by
  refine priced 10004 [(286,p 0xe9cc59d314916a40b51c528c4cf34518828c2),(285,p 0x3a731664b5245a9044d24418820c2),(858,p 0x3a73165cb52452903cd24418820c2),(285,p 0x529418c6)] ?_
  decide +kernel

theorem step15137 : Forces 15 137 12 [1,3,0,0,0,8,9,0,10,11,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step15138 : Forces 15 137 12 [1,3,0,0,0,8,9,0,10,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step6471 : Forces 15 137 11 [1,3,0,0,0,8,9,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15133⟩, step15134⟩, step15135⟩, True.intro⟩, True.intro⟩, step15136⟩, True.intro⟩, step15137⟩, True.intro⟩, step15138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6472 : Forces 15 137 11 [1,3,0,0,0,8,9,0,0,10,6,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1d398b1cc5195ca41c4a0c44f2c518828c2),(477,p 0x318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step6473 : Forces 15 137 11 [1,3,0,0,0,8,9,0,0,0,6,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step2647 : Forces 15 137 10 [1,3,0,0,0,8,9,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6467⟩, step6468⟩, step6469⟩, True.intro⟩, True.intro⟩, step6470⟩, step6471⟩, step6472⟩, True.intro⟩, step6473⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
