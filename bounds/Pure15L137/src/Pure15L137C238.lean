import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6498 : Forces 15 137 11 [1,3,0,0,0,9,8,0,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c4a0c44f34518828c2),(2,p 0x3a73165d754941c420c3cd24418820c2),(2,p 0x398c2aaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step15223 : Forces 15 137 12 [1,3,10,0,0,9,8,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e25062278c41852082902),(2,p 0x1d398b2ebaa4a0e21061e68841842082102),(2,p 0x1cc61555321071a2108)] ?_
  decide +kernel

theorem step15224 : Forces 15 137 12 [1,3,10,11,0,9,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d65729071283111ca40c51852882942),(1,p 0x1d398b2ebaa4a0e21061e3148)] ?_
  decide +kernel

theorem step15225 : Forces 15 137 12 [1,3,10,0,11,9,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0xe9cc59d657290712830841478c41862083102),(357,p 0x74e62cbae992838841858841842082102),(715,p 0x74e62cbae990838841858841842082102),(1785,p 0xaa64210)] ?_
  decide +kernel

theorem step15226 : Forces 15 137 12 [1,3,10,0,0,9,8,11,0,0,6,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0xe9cc59d5cb4a0524e25262278c41852082902),(909,p 0x74e62cbae4a5025271e58841842082102),(454,p 0x18c6172529162108),(909,p 0x5494a4294a)] ?_
  decide +kernel

theorem step15227 : Forces 15 137 12 [1,3,10,0,0,9,8,0,11,0,6,0,5,2] [] Required := by
  refine priced 10004 [(313,p 0xe9cc59d39492e5a0e29062678c41862083102),(156,p 0xe9cc59d31492e520e25062278c41862083102),(781,p 0xe9cc5972d49264a0e21061e58841842082102),(469,p 0x14a508420294a)] ?_
  decide +kernel

theorem step15228 : Forces 15 137 12 [1,3,10,0,0,9,8,0,0,11,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step15229 : Forces 15 137 12 [1,3,10,0,0,9,8,0,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step6499 : Forces 15 137 11 [1,3,10,0,0,9,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15224⟩, step15225⟩, True.intro⟩, True.intro⟩, step15226⟩, step15227⟩, step15228⟩, True.intro⟩, step15229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6500 : Forces 15 137 11 [1,3,0,10,0,9,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3acae520e250622394834518828c2),(1,p 0x1d398b2ebaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step15230 : Forces 15 137 12 [1,3,0,0,10,9,8,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e250610828f34518828c2),(2,p 0xe9cc5975d5250710830d24418820c2),(2,p 0xe630aaa99083891c318818c2)] ?_
  decide +kernel

theorem step27031 : Forces 15 137 13 [1,3,11,0,10,9,8,0,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d657290712830841478c41852082902),(2,p 0x74e62cbaea92838841868841842082102),(2,p 0x73185554c841c2108)] ?_
  decide +kernel

theorem step27032 : Forces 15 137 13 [1,3,11,12,10,9,8,0,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step34428 : Forces 15 137 14 [1,3,11,0,10,9,8,12,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34429 : Forces 15 137 14 [1,3,11,13,10,9,8,12,0,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step41926 : Forces 15 137 17 [1,3,11,0,10,9,8,12,13,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41927 : Forces 15 137 17 [1,3,11,16,10,9,8,12,13,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step41928 : Forces 15 137 17 [1,3,11,0,10,9,8,12,13,16,6,0,5,2] [] Required := by
  refine collision 5 8 8 10 29 ?_
  decide +kernel

theorem step41929 : Forces 15 137 17 [1,3,11,0,10,9,8,12,13,0,6,16,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step40197 : Forces 15 137 16 [1,3,11,0,10,9,8,12,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41928⟩, True.intro⟩, step41929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38187 : Forces 15 137 15 [1,3,11,0,10,9,8,12,13,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40197
  decide +kernel

theorem step34430 : Forces 15 137 14 [1,3,11,0,10,9,8,12,13,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38187
  decide +kernel

theorem step34431 : Forces 15 137 14 [1,3,11,0,10,9,8,12,0,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34432 : Forces 15 137 14 [1,3,11,0,10,9,8,12,0,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step27033 : Forces 15 137 13 [1,3,11,0,10,9,8,12,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34430⟩, step34431⟩, True.intro⟩, step34432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34433 : Forces 15 137 14 [1,3,11,0,10,9,8,0,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34434 : Forces 15 137 14 [1,3,11,13,10,9,8,0,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step41930 : Forces 15 137 17 [1,3,11,0,10,9,8,13,12,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41931 : Forces 15 137 17 [1,3,11,16,10,9,8,13,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step42544 : Forces 15 137 19 [1,3,11,0,10,9,8,13,12,16,6,0,5,2] [18] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42545 : Forces 15 137 19 [1,3,11,18,10,9,8,13,12,16,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 28 ?_
  decide +kernel

theorem step42546 : Forces 15 137 19 [1,3,11,0,10,9,8,13,12,16,6,18,5,2] [] Required := by
  refine collision 7 9 11 14 25 ?_
  decide +kernel

theorem step42439 : Forces 15 137 18 [1,3,11,0,10,9,8,13,12,16,6,0,5,2] [] Required := by
  refine splitGap ?_ step42544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41932 : Forces 15 137 17 [1,3,11,0,10,9,8,13,12,16,6,0,5,2] [] Required := by
  refine advance 5 7 ?_ step42439
  decide +kernel

theorem step41933 : Forces 15 137 17 [1,3,11,0,10,9,8,13,12,0,6,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step40198 : Forces 15 137 16 [1,3,11,0,10,9,8,13,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41932⟩, True.intro⟩, step41933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38188 : Forces 15 137 15 [1,3,11,0,10,9,8,13,12,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40198
  decide +kernel

theorem step34435 : Forces 15 137 14 [1,3,11,0,10,9,8,13,12,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38188
  decide +kernel

theorem step34436 : Forces 15 137 14 [1,3,11,0,10,9,8,0,12,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34437 : Forces 15 137 14 [1,3,11,0,10,9,8,0,12,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step27034 : Forces 15 137 13 [1,3,11,0,10,9,8,0,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34435⟩, True.intro⟩, step34436⟩, True.intro⟩, step34437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27035 : Forces 15 137 13 [1,3,11,0,10,9,8,0,0,12,6,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c7314657290712830841478c41852082902),(1,p 0x318c264210)] ?_
  decide +kernel

theorem step27036 : Forces 15 137 13 [1,3,11,0,10,9,8,0,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step15231 : Forces 15 137 12 [1,3,11,0,10,9,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27033⟩, step27034⟩, step27035⟩, True.intro⟩, step27036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15232 : Forces 15 137 12 [1,3,0,11,10,9,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62cebab96838a4184a0a34618830c2),(91,p 0x74e62ceb2b9683894184a0a34618830c2),(91,p 0x74e62ceb2b948389418420a34518828c2),(363,p 0x74e62ceaeb928389418420a2c518828c2),(91,p 0x3a73165d754941c420c24418820c2),(273,p 0x3a73165d74c941c420c24418820c2),(91,p 0x3a73165d74c941c420c24318818c2)] ?_
  decide +kernel

theorem step15233 : Forces 15 137 12 [1,3,0,0,10,9,8,11,0,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step27037 : Forces 15 137 13 [1,3,0,0,10,9,8,0,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34438 : Forces 15 137 14 [1,3,12,0,10,9,8,0,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34439 : Forces 15 137 14 [1,3,12,13,10,9,8,0,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step38189 : Forces 15 137 15 [1,3,12,0,10,9,8,13,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38190 : Forces 15 137 15 [1,3,12,14,10,9,8,13,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step38191 : Forces 15 137 15 [1,3,12,0,10,9,8,13,11,14,6,0,5,2] [] Required := by
  refine priced 10005 [(758,p 0x1d398b1cc50e62478c41862083102),(151,p 0x74e62c2108)] ?_
  decide +kernel

theorem step38192 : Forces 15 137 15 [1,3,12,0,10,9,8,13,11,0,6,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step34440 : Forces 15 137 14 [1,3,12,0,10,9,8,13,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38191⟩, True.intro⟩, step38192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34441 : Forces 15 137 14 [1,3,12,0,10,9,8,0,11,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34442 : Forces 15 137 14 [1,3,12,0,10,9,8,0,11,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step27038 : Forces 15 137 13 [1,3,12,0,10,9,8,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34440⟩, True.intro⟩, step34441⟩, True.intro⟩, step34442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27039 : Forces 15 137 13 [1,3,0,12,10,9,8,0,11,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step34443 : Forces 15 137 14 [1,3,0,0,10,9,8,12,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step34444 : Forces 15 137 14 [1,3,13,0,10,9,8,12,11,0,6,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step34445 : Forces 15 137 14 [1,3,0,13,10,9,8,12,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step34446 : Forces 15 137 14 [1,3,0,0,10,9,8,12,11,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34447 : Forces 15 137 14 [1,3,0,0,10,9,8,12,11,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step27040 : Forces 15 137 13 [1,3,0,0,10,9,8,12,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34444⟩, step34445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34446⟩, True.intro⟩, step34447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27041 : Forces 15 137 13 [1,3,0,0,10,9,8,0,11,12,6,0,5,2] [] Required := by
  refine priced 40 [(3,p 0x74e62c731439892e5a0e290612828f34618830c2),(1,p 0x1d318b1084091c318818c2)] ?_
  decide +kernel

theorem step27042 : Forces 15 137 13 [1,3,0,0,10,9,8,0,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step15234 : Forces 15 137 12 [1,3,0,0,10,9,8,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27038⟩, step27039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27040⟩, True.intro⟩, step27041⟩, True.intro⟩, step27042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15235 : Forces 15 137 12 [1,3,0,0,10,9,8,0,0,11,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step15236 : Forces 15 137 12 [1,3,0,0,10,9,8,0,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step6501 : Forces 15 137 11 [1,3,0,0,10,9,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15231⟩, step15232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15233⟩, step15234⟩, step15235⟩, True.intro⟩, step15236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15237 : Forces 15 137 12 [1,3,0,0,0,9,8,10,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c4a4c44f34518828c2),(2,p 0xe9cc5975ca4a04a4e3cd24418820c2),(2,p 0xe630aaa4a503491c318818c2)] ?_
  decide +kernel

theorem step27043 : Forces 15 137 13 [1,3,11,0,0,9,8,10,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0524e25262278c41852082902),(2,p 0x74e62cbae525025271e68841842082102),(2,p 0x731855525281a2108)] ?_
  decide +kernel

theorem step27044 : Forces 15 137 13 [1,3,11,12,0,9,8,10,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step34448 : Forces 15 137 14 [1,3,11,0,12,9,8,10,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34449 : Forces 15 137 14 [1,3,11,13,12,9,8,10,0,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step34450 : Forces 15 137 14 [1,3,11,0,12,9,8,10,13,0,6,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x1d398b3a62922d4816a38a51878c41862083102),(1072,p 0x3a73165cb52458841842082102),(1071,p 0x5294)] ?_
  decide +kernel

theorem step34451 : Forces 15 137 14 [1,3,11,0,12,9,8,10,0,13,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d2814938949868a41852082902)] ?_
  decide +kernel

theorem step34452 : Forces 15 137 14 [1,3,11,0,12,9,8,10,0,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step27045 : Forces 15 137 13 [1,3,11,0,12,9,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34450⟩, step34451⟩, True.intro⟩, step34452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27046 : Forces 15 137 13 [1,3,11,0,0,9,8,10,12,0,6,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step27047 : Forces 15 137 13 [1,3,11,0,0,9,8,10,0,12,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step27048 : Forces 15 137 13 [1,3,11,0,0,9,8,10,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step15238 : Forces 15 137 12 [1,3,11,0,0,9,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27044⟩, step27045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27046⟩, step27047⟩, True.intro⟩, step27048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15239 : Forces 15 137 12 [1,3,0,11,0,9,8,10,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d64b4a0524e252622394834518828c2),(1,p 0x74e62cbae525025271e314824418820c2)] ?_
  decide +kernel

theorem step27049 : Forces 15 137 13 [1,3,0,0,11,9,8,10,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e62ceb25a50292712930f34518828c2),(2,p 0x3a73165d7292812938d24418820c2),(2,p 0x398c2aa9294091c318818c2)] ?_
  decide +kernel

theorem step34453 : Forces 15 137 14 [1,3,12,0,11,9,8,10,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34454 : Forces 15 137 14 [1,3,12,13,11,9,8,10,0,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step38193 : Forces 15 137 15 [1,3,12,0,11,9,8,10,13,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38194 : Forces 15 137 15 [1,3,12,14,11,9,8,10,13,0,6,0,5,2] [] Required := by
  refine collision 1 5 5 9 40 ?_
  decide +kernel

theorem step38195 : Forces 15 137 15 [1,3,12,0,11,9,8,10,13,14,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step38196 : Forces 15 137 15 [1,3,12,0,11,9,8,10,13,0,6,14,5,2] [] Required := by
  refine collision 5 8 10 14 27 ?_
  decide +kernel

theorem step34455 : Forces 15 137 14 [1,3,12,0,11,9,8,10,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38195⟩, True.intro⟩, step38196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34456 : Forces 15 137 14 [1,3,12,0,11,9,8,10,0,13,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d2814938949868a41852082902)] ?_
  decide +kernel

theorem step34457 : Forces 15 137 14 [1,3,12,0,11,9,8,10,0,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step27050 : Forces 15 137 13 [1,3,12,0,11,9,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34455⟩, step34456⟩, True.intro⟩, step34457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27051 : Forces 15 137 13 [1,3,0,12,11,9,8,10,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x3a731675d2d2816938a4984a4a34618830c2),(91,p 0x3a73167592d281693894984a4a34618830c2),(91,p 0x1d398b3ac96940a49c4a4c34518828c2),(363,p 0x1d398b3ab96940949c4a4c2c518828c2),(91,p 0xe9cc5975ca4a04a4e24418820c2),(273,p 0xe9cc5975c94a04a4e24418820c2),(91,p 0xe9cc5975c94a04a4e24318818c2)] ?_
  decide +kernel

theorem step27052 : Forces 15 137 13 [1,3,0,0,11,9,8,10,12,0,6,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x3a731674c5245a902d4714a30f2c518828c2),(1072,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step27053 : Forces 15 137 13 [1,3,0,0,11,9,8,10,0,12,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step27054 : Forces 15 137 13 [1,3,0,0,11,9,8,10,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step15240 : Forces 15 137 12 [1,3,0,0,11,9,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27050⟩, step27051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27052⟩, step27053⟩, True.intro⟩, step27054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15241 : Forces 15 137 12 [1,3,0,0,0,9,8,10,11,0,6,0,5,2] [] Required := by
  refine priced 10004 [(286,p 0xe9cc59d314916a40b51c528c4cf34518828c2),(285,p 0x3a731664b5245a9044d24418820c2),(858,p 0x3a73165cb52452903cd24418820c2),(285,p 0x529418c6)] ?_
  decide +kernel

theorem step15242 : Forces 15 137 12 [1,3,0,0,0,9,8,10,0,11,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step15243 : Forces 15 137 12 [1,3,0,0,0,9,8,10,0,0,6,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step6502 : Forces 15 137 11 [1,3,0,0,0,9,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15238⟩, step15239⟩, step15240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15241⟩, step15242⟩, True.intro⟩, step15243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15244 : Forces 15 137 12 [1,3,0,0,0,9,8,0,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step15245 : Forces 15 137 12 [1,3,11,0,0,9,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 10006 [(110,p 0xe9cc59d3949325a0e2d062688e41872083902),(330,p 0xe9cc59d39492e5a0e29062678c41862083102),(769,p 0xe9cc5972d49264a0e21061e58841842082102),(110,p 0x14a508420294a)] ?_
  decide +kernel

theorem step15246 : Forces 15 137 12 [1,3,0,11,0,9,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e250622394834518828c2),(1,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step27055 : Forces 15 137 13 [1,3,0,0,11,9,8,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34458 : Forces 15 137 14 [1,3,12,0,11,9,8,0,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34459 : Forces 15 137 14 [1,3,12,13,11,9,8,0,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step38197 : Forces 15 137 15 [1,3,12,0,11,9,8,13,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38198 : Forces 15 137 15 [1,3,12,14,11,9,8,13,10,0,6,0,5,2] [] Required := by
  refine collision 1 5 5 9 40 ?_
  decide +kernel

theorem step38199 : Forces 15 137 15 [1,3,12,0,11,9,8,13,10,14,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step38200 : Forces 15 137 15 [1,3,12,0,11,9,8,13,10,0,6,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step34460 : Forces 15 137 14 [1,3,12,0,11,9,8,13,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38199⟩, True.intro⟩, step38200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34461 : Forces 15 137 14 [1,3,12,0,11,9,8,0,10,13,6,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step34462 : Forces 15 137 14 [1,3,12,0,11,9,8,0,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step27056 : Forces 15 137 13 [1,3,12,0,11,9,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34460⟩, True.intro⟩, step34461⟩, True.intro⟩, step34462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27057 : Forces 15 137 13 [1,3,0,12,11,9,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step27058 : Forces 15 137 13 [1,3,0,0,11,9,8,12,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step27059 : Forces 15 137 13 [1,3,0,0,11,9,8,0,10,12,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step27060 : Forces 15 137 13 [1,3,0,0,11,9,8,0,10,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step15247 : Forces 15 137 12 [1,3,0,0,11,9,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27056⟩, step27057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27058⟩, True.intro⟩, step27059⟩, True.intro⟩, step27060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15248 : Forces 15 137 12 [1,3,0,0,0,9,8,11,10,0,6,0,5,2] [] Required := by
  refine priced 10004 [(286,p 0xe9cc59d314916a40b51c528c4cf34518828c2),(285,p 0x3a731664b5245a9044d24418820c2),(858,p 0x3a73165cb52452903cd24418820c2),(285,p 0x529418c6)] ?_
  decide +kernel

theorem step15249 : Forces 15 137 12 [1,3,0,0,0,9,8,0,10,11,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step15250 : Forces 15 137 12 [1,3,0,0,0,9,8,0,10,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step6503 : Forces 15 137 11 [1,3,0,0,0,9,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15245⟩, step15246⟩, step15247⟩, True.intro⟩, True.intro⟩, step15248⟩, True.intro⟩, step15249⟩, True.intro⟩, step15250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6504 : Forces 15 137 11 [1,3,0,0,0,9,8,0,0,10,6,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1d398b1cc5195ca41c4a0c44f2c518828c2),(477,p 0x318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step6505 : Forces 15 137 11 [1,3,0,0,0,9,8,0,0,0,6,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step2656 : Forces 15 137 10 [1,3,0,0,0,9,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6499⟩, step6500⟩, step6501⟩, True.intro⟩, True.intro⟩, step6502⟩, step6503⟩, step6504⟩, True.intro⟩, step6505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2657 : Forces 15 137 10 [1,3,0,0,0,0,8,9,0,0,6,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x3a73167572d2814939344f2c518828c2),(666,p 0x3a73165d7292812939144b24418820c2)] ?_
  decide +kernel

theorem step6506 : Forces 15 137 11 [1,3,0,0,0,0,8,0,9,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524b94839344f34518828c2),(2,p 0x3a73165cb524a9283913cd24418820c2),(2,p 0x731854a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step15251 : Forces 15 137 12 [1,3,10,0,0,0,8,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c9a278c41852082902),(2,p 0x1d398b2e5a9254941c89e68841842082102),(2,p 0x398c2a52924c841c79a2108)] ?_
  decide +kernel

theorem step15252 : Forces 15 137 12 [1,3,10,11,0,0,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 9998 [(617,p 0xe9cc5992d492e520e4cf18a40a51852882942),(494,p 0xe9cc5992d492a4a0e44f18a40a51852882942),(370,p 0x1d398b2e5a924c941c79a2948),(618,p 0xa528318c)] ?_
  decide +kernel

theorem step27061 : Forces 15 137 13 [1,3,10,0,11,0,8,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27062 : Forces 15 137 13 [1,3,10,12,11,0,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step27063 : Forces 15 137 13 [1,3,10,0,11,12,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 10004 [(244,p 0x74e62ce9ca4972d0712830941478c41862083102),(244,p 0x74e62ce9aa4972d0712830941478c41862083102),(732,p 0x3a73165cb524992838841858841842082102),(487,p 0xa5284210)] ?_
  decide +kernel

theorem step27064 : Forces 15 137 13 [1,3,10,0,11,0,8,12,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(781,p 0x74e62ce96a48b520528e4c831468a41852082902),(157,p 0x3a731664b524529044831468a41852082902),(312,p 0x1d398b2e5a9244731458841842082102),(1094,p 0x318c)] ?_
  decide +kernel

theorem step27065 : Forces 15 137 13 [1,3,10,0,11,0,8,0,9,12,6,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step27066 : Forces 15 137 13 [1,3,10,0,11,0,8,0,9,0,6,12,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x192d49264a0e3c731458a41842082102),(1428,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step15253 : Forces 15 137 12 [1,3,10,0,11,0,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27062⟩, True.intro⟩, step27063⟩, True.intro⟩, step27064⟩, True.intro⟩, step27065⟩, True.intro⟩, step27066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15254 : Forces 15 137 12 [1,3,10,0,0,11,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 10006 [(110,p 0xe9cc59d3949325a0e2d062688e41872083902),(330,p 0xe9cc59d39492e5a0e29062678c41862083102),(769,p 0xe9cc5972d49264a0e21061e58841842082102),(110,p 0x14a508420294a)] ?_
  decide +kernel

theorem step15255 : Forces 15 137 12 [1,3,10,0,0,0,8,11,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x74e62cb96a48a52089e58a41842082102),(1666,p 0x294a1a294a)] ?_
  decide +kernel

theorem step15256 : Forces 15 137 12 [1,3,10,0,0,0,8,0,9,11,6,0,5,2] [] Required := by
  refine priced 10004 [(183,p 0xe9cc58e62873125cb41caa678c41862083102),(342,p 0xe9cc58e62873125cb41caa278c41862083102),(183,p 0xe9cc58e62873125cb41caa278c41852082902),(91,p 0xe9cc58e62873125ca41c99e68a41852082902),(46,p 0x74e62c63145ca41c99e58841842082102),(23,p 0x3a63164c941c79a58841842082102)] ?_
  decide +kernel

theorem step15257 : Forces 15 137 12 [1,3,10,0,0,0,8,0,9,0,6,11,5,2] [] Required := by
  refine priced 10001 [(588,p 0x325a9254941c89e68841842082102),(588,p 0x325a924c941c79e58841842082102),(589,p 0x2e5a924c941c79e58841842082102),(588,p 0x2a52924c841c79a2108)] ?_
  decide +kernel

theorem step6507 : Forces 15 137 11 [1,3,10,0,0,0,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15252⟩, step15253⟩, step15254⟩, True.intro⟩, step15255⟩, True.intro⟩, step15256⟩, True.intro⟩, step15257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6508 : Forces 15 137 11 [1,3,0,10,0,0,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 10003 [(139,p 0x1d398b3a72925cb41caa641483c618830c2),(278,p 0x1d398b3a62925ca41c9a239482c518828c2),(139,p 0x1d398b3a62925ca41c99e39482c518828c2),(277,p 0x1d398b2e5a9254941c89e31482c418820c2),(278,p 0x1d398b2e5a9254941c89e314824418820c2),(139,p 0x1d398b2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step15258 : Forces 15 137 12 [1,3,0,0,10,0,8,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step27067 : Forces 15 137 13 [1,3,11,0,10,0,8,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27068 : Forces 15 137 13 [1,3,11,12,10,0,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step34463 : Forces 15 137 14 [1,3,11,0,10,12,8,0,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34464 : Forces 15 137 14 [1,3,11,13,10,12,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step34465 : Forces 15 137 14 [1,3,11,0,10,12,8,13,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step34466 : Forces 15 137 14 [1,3,11,0,10,12,8,0,9,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step34467 : Forces 15 137 14 [1,3,11,0,10,12,8,0,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step27069 : Forces 15 137 13 [1,3,11,0,10,12,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34465⟩, True.intro⟩, step34466⟩, True.intro⟩, step34467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34468 : Forces 15 137 14 [1,3,11,0,10,0,8,12,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34469 : Forces 15 137 14 [1,3,11,13,10,0,8,12,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x3a731674e5245a902d472a498a1cc40c61863083182),(91,p 0x3a731674c5245a902d4726498a1cc40c61863083182),(91,p 0xe9cc59d314916a40a51c99062873103186),(363,p 0x3a731674b5245a904c83143188),(91,p 0x3a73165cb52452904473143188),(364,p 0xe9cc5972d4922398a),(91,p 0x318c)] ?_
  decide +kernel

theorem step34470 : Forces 15 137 14 [1,3,11,0,10,13,8,12,9,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step34471 : Forces 15 137 14 [1,3,11,0,10,0,8,12,9,13,6,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step34472 : Forces 15 137 14 [1,3,11,0,10,0,8,12,9,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step27070 : Forces 15 137 13 [1,3,11,0,10,0,8,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34469⟩, True.intro⟩, step34470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34471⟩, True.intro⟩, step34472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27071 : Forces 15 137 13 [1,3,11,0,10,0,8,0,9,12,6,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step27072 : Forces 15 137 13 [1,3,11,0,10,0,8,0,9,0,6,12,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x192d49264a0e3c731458a41842082102),(1428,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step15259 : Forces 15 137 12 [1,3,11,0,10,0,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27068⟩, True.intro⟩, step27069⟩, True.intro⟩, step27070⟩, True.intro⟩, step27071⟩, True.intro⟩, step27072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15260 : Forces 15 137 12 [1,3,0,11,10,0,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e4c8314398834518828c2),(1,p 0xe9cc5972d492a4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step27073 : Forces 15 137 13 [1,3,0,0,10,11,8,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34473 : Forces 15 137 14 [1,3,12,0,10,11,8,0,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34474 : Forces 15 137 14 [1,3,12,13,10,11,8,0,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step34475 : Forces 15 137 14 [1,3,12,0,10,11,8,13,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step34476 : Forces 15 137 14 [1,3,12,0,10,11,8,0,9,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34477 : Forces 15 137 14 [1,3,12,0,10,11,8,0,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step27074 : Forces 15 137 13 [1,3,12,0,10,11,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34475⟩, True.intro⟩, step34476⟩, True.intro⟩, step34477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27075 : Forces 15 137 13 [1,3,0,12,10,11,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step27076 : Forces 15 137 13 [1,3,0,0,10,11,8,12,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step27077 : Forces 15 137 13 [1,3,0,0,10,11,8,0,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step27078 : Forces 15 137 13 [1,3,0,0,10,11,8,0,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step15261 : Forces 15 137 12 [1,3,0,0,10,11,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27074⟩, step27075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27076⟩, True.intro⟩, step27077⟩, True.intro⟩, step27078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15262 : Forces 15 137 12 [1,3,0,0,10,0,8,11,9,0,6,0,5,2] [] Required := by
  refine priced 100 [(5,p 0xe9cc59d314916a40b51c992628f2c518828c2),(2,p 0xe9cc5992d4916a40a51c990628f2c518828c2),(6,p 0x3a73165cb52488e628b24418820c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step15263 : Forces 15 137 12 [1,3,0,0,10,0,8,0,9,11,6,0,5,2] [] Required := by
  refine priced 42 [(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(2,p 0xe9cc58e62863125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628d2c518828c2)] ?_
  decide +kernel

theorem step15264 : Forces 15 137 12 [1,3,0,0,10,0,8,0,9,0,6,11,5,2] [] Required := by
  refine priced 10003 [(217,p 0x3a62925ca41c990628f34518828c2),(435,p 0x3a629254941c990628f2c518828c2),(218,p 0x3a5a9254941c88e628d2c518828c2),(652,p 0x2e52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step6509 : Forces 15 137 11 [1,3,0,0,10,0,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15259⟩, step15260⟩, True.intro⟩, step15261⟩, True.intro⟩, step15262⟩, True.intro⟩, step15263⟩, True.intro⟩, step15264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15265 : Forces 15 137 12 [1,3,0,0,0,10,8,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step15266 : Forces 15 137 12 [1,3,11,0,0,10,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 10006 [(110,p 0xe9cc59d3949325a0e2d062688e41872083902),(330,p 0xe9cc59d39492e5a0e29062678c41862083102),(769,p 0xe9cc5972d49264a0e21061e58841842082102),(110,p 0x14a508420294a)] ?_
  decide +kernel

theorem step15267 : Forces 15 137 12 [1,3,0,11,0,10,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e250622394834518828c2),(1,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step27079 : Forces 15 137 13 [1,3,0,0,11,10,8,0,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34478 : Forces 15 137 14 [1,3,12,0,11,10,8,0,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34479 : Forces 15 137 14 [1,3,12,13,11,10,8,0,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step34480 : Forces 15 137 14 [1,3,12,0,11,10,8,13,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step34481 : Forces 15 137 14 [1,3,12,0,11,10,8,0,9,13,6,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step34482 : Forces 15 137 14 [1,3,12,0,11,10,8,0,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step27080 : Forces 15 137 13 [1,3,12,0,11,10,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34480⟩, True.intro⟩, step34481⟩, True.intro⟩, step34482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27081 : Forces 15 137 13 [1,3,0,12,11,10,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step27082 : Forces 15 137 13 [1,3,0,0,11,10,8,12,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step27083 : Forces 15 137 13 [1,3,0,0,11,10,8,0,9,12,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step27084 : Forces 15 137 13 [1,3,0,0,11,10,8,0,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step15268 : Forces 15 137 12 [1,3,0,0,11,10,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27080⟩, step27081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27082⟩, True.intro⟩, step27083⟩, True.intro⟩, step27084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15269 : Forces 15 137 12 [1,3,0,0,0,10,8,11,9,0,6,0,5,2] [] Required := by
  refine priced 10004 [(286,p 0xe9cc59d314916a40b51c528c4cf34518828c2),(285,p 0x3a731664b5245a9044d24418820c2),(858,p 0x3a73165cb52452903cd24418820c2),(285,p 0x529418c6)] ?_
  decide +kernel

theorem step15270 : Forces 15 137 12 [1,3,0,0,0,10,8,0,9,11,6,0,5,2] [] Required := by
  refine priced 10003 [(126,p 0xe9cc58e628731264b41c5a0c4cf34618830c2),(566,p 0xe9cc58e62873125cb41c520c44f34618830c2),(189,p 0x74e62c631454941c420c3cb24418820c2),(62,p 0x1d318b26420e3491c318818c2)] ?_
  decide +kernel

theorem step15271 : Forces 15 137 12 [1,3,0,0,0,10,8,0,9,0,6,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step6510 : Forces 15 137 11 [1,3,0,0,0,10,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15266⟩, step15267⟩, step15268⟩, True.intro⟩, True.intro⟩, step15269⟩, True.intro⟩, step15270⟩, True.intro⟩, step15271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6511 : Forces 15 137 11 [1,3,0,0,0,0,8,10,9,0,6,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x1d398b3a62922d4816a3934cf2c518828c2),(175,p 0x1d398b325a922d4814a39344d2c518828c2),(527,p 0xe9cc5972d4914a4113cd24418820c2),(351,p 0xe9cc5972d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step6512 : Forces 15 137 11 [1,3,0,0,0,0,8,0,9,10,6,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x1d398b1cc50e624b96839544f34518828c2),(313,p 0x1d398b1cc50c624b94839344f34518828c2),(313,p 0x1d398b1cc50c624b94839344f2c518828c2),(624,p 0x631818c6)] ?_
  decide +kernel

theorem step6513 : Forces 15 137 11 [1,3,0,0,0,0,8,0,9,0,6,10,5,2] [] Required := by
  refine priced 10000 [(278,p 0x74e524a94839344f2c518828c2),(833,p 0x64b52499283913cd24418820c2),(833,p 0x5ca524992838f34b1c318818c2)] ?_
  decide +kernel

theorem step2658 : Forces 15 137 10 [1,3,0,0,0,0,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6507⟩, step6508⟩, step6509⟩, step6510⟩, True.intro⟩, step6511⟩, True.intro⟩, step6512⟩, True.intro⟩, step6513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2659 : Forces 15 137 10 [1,3,0,0,0,0,8,0,0,9,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a7316398a32b94839344f2c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step2660 : Forces 15 137 10 [1,3,0,0,0,0,8,0,0,0,6,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xeb2b94839344f34518828c2),(2,p 0xbaea9283913cd24418820c2),(2,p 0xaaa990838f3491c318818c2)] ?_
  decide +kernel

theorem step2661 : Forces 15 137 10 [1,3,0,0,0,0,0,8,0,0,6,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x74e62ceb25a5055344f34518828c2),(2,p 0x74e62cbae52504d13cd24418820c2),(2,p 0xe630aaa4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step2662 : Forces 15 137 10 [1,3,9,0,0,0,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 9999 [(156,p 0x3a73167572d282a9a268a41852082902),(625,p 0x3a73167572d28269a268a41852082902),(156,p 0x3a73166572d28269a268a41852082902),(313,p 0x3a73165d729282689e58841842082102),(156,p 0x154c94a089a294a),(157,p 0x94a479a294a)] ?_
  decide +kernel

end Pure15L137
