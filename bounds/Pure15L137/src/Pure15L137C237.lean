import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6490 : Forces 15 137 11 [1,3,0,0,9,0,8,0,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c990628f34518828c2),(2,p 0x3a73165d754941c88e628d24418820c2),(2,p 0x73185554c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step15195 : Forces 15 137 12 [1,3,10,0,9,0,8,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e4c831478c41852082902),(2,p 0x1d398b2ebaa4a0e44731468841842082102),(2,p 0x398c2aaa6420e3c63142108)] ?_
  decide +kernel

theorem step15196 : Forces 15 137 12 [1,3,10,11,9,0,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c99062873103186),(2,p 0x1d398b2ebaa4a0e4473143188),(2,p 0x1cc61555321071e318a)] ?_
  decide +kernel

theorem step26989 : Forces 15 137 13 [1,3,10,0,9,11,8,0,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d657290712830841478c41852082902),(2,p 0x74e62cbaea92838841868841842082102),(2,p 0x73185554c841c2108)] ?_
  decide +kernel

theorem step26990 : Forces 15 137 13 [1,3,10,12,9,11,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ceb2b948389418420a),(2,p 0x3a73165d754941c420c),(2,p 0x398c2aaa6420e)] ?_
  decide +kernel

theorem step26991 : Forces 15 137 13 [1,3,10,0,9,11,8,12,0,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step40185 : Forces 15 137 16 [1,3,10,0,9,11,8,0,12,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step40186 : Forces 15 137 16 [1,3,10,15,9,11,8,0,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step40187 : Forces 15 137 16 [1,3,10,0,9,11,8,15,12,0,6,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0xe9cc59d314916a40a51c78c41862083102),(1072,p 0x3a73165cb52458841842082102)] ?_
  decide +kernel

theorem step41910 : Forces 15 137 17 [1,3,10,0,9,11,8,0,12,15,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41911 : Forces 15 137 17 [1,3,10,16,9,11,8,0,12,15,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624b948389418420a),(2,p 0x3a731654941c420c),(2,p 0x398c26420e)] ?_
  decide +kernel

theorem step41912 : Forces 15 137 17 [1,3,10,0,9,11,8,16,12,15,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 28 ?_
  decide +kernel

theorem step41913 : Forces 15 137 17 [1,3,10,0,9,11,8,0,12,15,6,16,5,2] [] Required := by
  refine collision 9 11 11 13 21 ?_
  decide +kernel

theorem step40188 : Forces 15 137 16 [1,3,10,0,9,11,8,0,12,15,6,0,5,2] [] Required := by
  refine splitGap ?_ step41910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40189 : Forces 15 137 16 [1,3,10,0,9,11,8,0,12,0,6,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step38171 : Forces 15 137 15 [1,3,10,0,9,11,8,0,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step40185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40187⟩, True.intro⟩, step40188⟩, True.intro⟩, step40189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34386 : Forces 15 137 14 [1,3,10,0,9,11,8,0,12,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38171
  decide +kernel

theorem step26992 : Forces 15 137 13 [1,3,10,0,9,11,8,0,12,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step34386
  decide +kernel

theorem step26993 : Forces 15 137 13 [1,3,10,0,9,11,8,0,0,12,6,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c7314657290712830841478c41852082902),(1,p 0x318c264210)] ?_
  decide +kernel

theorem step26994 : Forces 15 137 13 [1,3,10,0,9,11,8,0,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step15197 : Forces 15 137 12 [1,3,10,0,9,11,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26991⟩, step26992⟩, step26993⟩, True.intro⟩, step26994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15198 : Forces 15 137 12 [1,3,10,0,9,0,8,11,0,0,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc59d5cb4a04a4e4c831468a41852082902),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step26995 : Forces 15 137 13 [1,3,10,0,9,0,8,0,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step26996 : Forces 15 137 13 [1,3,10,12,9,0,8,0,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step40190 : Forces 15 137 16 [1,3,10,0,9,12,8,0,11,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step40191 : Forces 15 137 16 [1,3,10,15,9,12,8,0,11,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step41914 : Forces 15 137 17 [1,3,10,0,9,12,8,15,11,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41915 : Forces 15 137 17 [1,3,10,16,9,12,8,15,11,0,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step42430 : Forces 15 137 18 [1,3,10,0,9,12,8,15,11,16,6,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42431 : Forces 15 137 18 [1,3,10,17,9,12,8,15,11,16,6,0,5,2] [] Required := by
  refine collision 2 4 8 10 27 ?_
  decide +kernel

theorem step42432 : Forces 15 137 18 [1,3,10,0,9,12,8,15,11,16,6,17,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step41916 : Forces 15 137 17 [1,3,10,0,9,12,8,15,11,16,6,0,5,2] [] Required := by
  refine splitGap ?_ step42430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41917 : Forces 15 137 17 [1,3,10,0,9,12,8,15,11,0,6,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step40192 : Forces 15 137 16 [1,3,10,0,9,12,8,15,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41916⟩, True.intro⟩, step41917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40193 : Forces 15 137 16 [1,3,10,0,9,12,8,0,11,15,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step40194 : Forces 15 137 16 [1,3,10,0,9,12,8,0,11,0,6,15,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step38172 : Forces 15 137 15 [1,3,10,0,9,12,8,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step40190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40192⟩, True.intro⟩, step40193⟩, True.intro⟩, step40194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34387 : Forces 15 137 14 [1,3,10,0,9,12,8,0,11,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38172
  decide +kernel

theorem step26997 : Forces 15 137 13 [1,3,10,0,9,12,8,0,11,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step34387
  decide +kernel

theorem step26998 : Forces 15 137 13 [1,3,10,0,9,0,8,12,11,0,6,0,5,2] [] Required := by
  refine priced 10002 [(781,p 0x74e62ce96a48b520528e4c831468a41852082902),(157,p 0x3a731664b524529044831468a41852082902),(312,p 0x1d398b2e5a9244731458841842082102),(1094,p 0x318c)] ?_
  decide +kernel

theorem step26999 : Forces 15 137 13 [1,3,10,0,9,0,8,0,11,12,6,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step27000 : Forces 15 137 13 [1,3,10,0,9,0,8,0,11,0,6,12,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x192d49264a0e3c731458a41842082102),(1428,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step15199 : Forces 15 137 12 [1,3,10,0,9,0,8,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26996⟩, True.intro⟩, step26997⟩, True.intro⟩, step26998⟩, True.intro⟩, step26999⟩, True.intro⟩, step27000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15200 : Forces 15 137 12 [1,3,10,0,9,0,8,0,0,11,6,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0xe9cc58e628cae520e4c831468a41852082902)] ?_
  decide +kernel

theorem step15201 : Forces 15 137 12 [1,3,10,0,9,0,8,0,0,0,6,11,5,2] [] Required := by
  refine priced 10003 [(37,p 0x3acae520e4c831478c41862083102),(593,p 0x3acae520e4c831478c41852082902),(36,p 0x3acae520e4c831468c41852082902),(13,p 0x36bae520e4c831468c41852082902),(73,p 0x2ebaa4a0e44731468a41842082102),(131,p 0x2ebaa4a0e44731468841842082102),(74,p 0x2eba64a0e44731458841842082102),(122,p 0x2eaa6420e3c631448841842082102),(352,p 0x2aaa6420e3c63142108),(24,p 0x154c9420318c),(148,p 0x154c8420318c)] ?_
  decide +kernel

theorem step6491 : Forces 15 137 11 [1,3,10,0,9,0,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15196⟩, True.intro⟩, step15197⟩, True.intro⟩, step15198⟩, step15199⟩, step15200⟩, True.intro⟩, step15201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6492 : Forces 15 137 11 [1,3,0,10,9,0,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3acae520e4c8314398834518828c2),(1,p 0x1d398b2ebaa4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step15202 : Forces 15 137 12 [1,3,0,0,9,10,8,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e250610828f34518828c2),(2,p 0xe9cc5975d5250710830d24418820c2),(2,p 0xe630aaa99083891c318818c2)] ?_
  decide +kernel

theorem step27001 : Forces 15 137 13 [1,3,11,0,9,10,8,0,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d657290712830841478c41852082902),(2,p 0x74e62cbaea92838841868841842082102),(2,p 0x73185554c841c2108)] ?_
  decide +kernel

theorem step27002 : Forces 15 137 13 [1,3,11,12,9,10,8,0,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step34388 : Forces 15 137 14 [1,3,11,0,9,10,8,12,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34389 : Forces 15 137 14 [1,3,11,13,9,10,8,12,0,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step41918 : Forces 15 137 17 [1,3,11,0,9,10,8,12,13,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41919 : Forces 15 137 17 [1,3,11,16,9,10,8,12,13,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step42433 : Forces 15 137 18 [1,3,11,0,9,10,8,12,13,16,6,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42434 : Forces 15 137 18 [1,3,11,17,9,10,8,12,13,16,6,0,5,2] [] Required := by
  refine collision 2 6 7 11 47 ?_
  decide +kernel

theorem step42435 : Forces 15 137 18 [1,3,11,0,9,10,8,12,13,16,6,17,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step41920 : Forces 15 137 17 [1,3,11,0,9,10,8,12,13,16,6,0,5,2] [] Required := by
  refine splitGap ?_ step42433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41921 : Forces 15 137 17 [1,3,11,0,9,10,8,12,13,0,6,16,5,2] [] Required := by
  refine collision 4 7 10 13 27 ?_
  decide +kernel

theorem step40195 : Forces 15 137 16 [1,3,11,0,9,10,8,12,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41920⟩, True.intro⟩, step41921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38173 : Forces 15 137 15 [1,3,11,0,9,10,8,12,13,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40195
  decide +kernel

theorem step34390 : Forces 15 137 14 [1,3,11,0,9,10,8,12,13,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38173
  decide +kernel

theorem step34391 : Forces 15 137 14 [1,3,11,0,9,10,8,12,0,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34392 : Forces 15 137 14 [1,3,11,0,9,10,8,12,0,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step27003 : Forces 15 137 13 [1,3,11,0,9,10,8,12,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34390⟩, step34391⟩, True.intro⟩, step34392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34393 : Forces 15 137 14 [1,3,11,0,9,10,8,0,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34394 : Forces 15 137 14 [1,3,11,13,9,10,8,0,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step41922 : Forces 15 137 17 [1,3,11,0,9,10,8,13,12,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41923 : Forces 15 137 17 [1,3,11,16,9,10,8,13,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step42436 : Forces 15 137 18 [1,3,11,0,9,10,8,13,12,16,6,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42437 : Forces 15 137 18 [1,3,11,17,9,10,8,13,12,16,6,0,5,2] [] Required := by
  refine collision 2 4 8 10 28 ?_
  decide +kernel

theorem step42438 : Forces 15 137 18 [1,3,11,0,9,10,8,13,12,16,6,17,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step41924 : Forces 15 137 17 [1,3,11,0,9,10,8,13,12,16,6,0,5,2] [] Required := by
  refine splitGap ?_ step42436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41925 : Forces 15 137 17 [1,3,11,0,9,10,8,13,12,0,6,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step40196 : Forces 15 137 16 [1,3,11,0,9,10,8,13,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41924⟩, True.intro⟩, step41925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38174 : Forces 15 137 15 [1,3,11,0,9,10,8,13,12,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40196
  decide +kernel

theorem step34395 : Forces 15 137 14 [1,3,11,0,9,10,8,13,12,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38174
  decide +kernel

theorem step34396 : Forces 15 137 14 [1,3,11,0,9,10,8,0,12,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34397 : Forces 15 137 14 [1,3,11,0,9,10,8,0,12,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step27004 : Forces 15 137 13 [1,3,11,0,9,10,8,0,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34395⟩, True.intro⟩, step34396⟩, True.intro⟩, step34397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27005 : Forces 15 137 13 [1,3,11,0,9,10,8,0,0,12,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step27006 : Forces 15 137 13 [1,3,11,0,9,10,8,0,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step15203 : Forces 15 137 12 [1,3,11,0,9,10,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27003⟩, step27004⟩, step27005⟩, True.intro⟩, step27006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15204 : Forces 15 137 12 [1,3,0,11,9,10,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62cebab96838a4184a0a34618830c2),(91,p 0x74e62ceb2b9683894184a0a34618830c2),(91,p 0x74e62ceb2b948389418420a34518828c2),(363,p 0x74e62ceaeb928389418420a2c518828c2),(91,p 0x3a73165d754941c420c24418820c2),(273,p 0x3a73165d74c941c420c24418820c2),(91,p 0x3a73165d74c941c420c24318818c2)] ?_
  decide +kernel

theorem step15205 : Forces 15 137 12 [1,3,0,0,9,10,8,11,0,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step27007 : Forces 15 137 13 [1,3,0,0,9,10,8,0,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34398 : Forces 15 137 14 [1,3,12,0,9,10,8,0,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34399 : Forces 15 137 14 [1,3,12,13,9,10,8,0,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step38175 : Forces 15 137 15 [1,3,12,0,9,10,8,13,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38176 : Forces 15 137 15 [1,3,12,14,9,10,8,13,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e),(2,p 0x3a73165cb5245290),(2,p 0x398c2a5292)] ?_
  decide +kernel

theorem step38177 : Forces 15 137 15 [1,3,12,0,9,10,8,13,11,14,6,0,5,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step38178 : Forces 15 137 15 [1,3,12,0,9,10,8,13,11,0,6,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step34400 : Forces 15 137 14 [1,3,12,0,9,10,8,13,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38177⟩, True.intro⟩, step38178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34401 : Forces 15 137 14 [1,3,12,0,9,10,8,0,11,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34402 : Forces 15 137 14 [1,3,12,0,9,10,8,0,11,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step27008 : Forces 15 137 13 [1,3,12,0,9,10,8,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34400⟩, True.intro⟩, step34401⟩, True.intro⟩, step34402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27009 : Forces 15 137 13 [1,3,0,12,9,10,8,0,11,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step34403 : Forces 15 137 14 [1,3,0,0,9,10,8,12,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step38179 : Forces 15 137 15 [1,3,13,0,9,10,8,12,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38180 : Forces 15 137 15 [1,3,13,14,9,10,8,12,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step38181 : Forces 15 137 15 [1,3,13,0,9,10,8,12,11,14,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step38182 : Forces 15 137 15 [1,3,13,0,9,10,8,12,11,0,6,14,5,2] [] Required := by
  refine collision 4 6 11 13 19 ?_
  decide +kernel

theorem step34404 : Forces 15 137 14 [1,3,13,0,9,10,8,12,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38181⟩, True.intro⟩, step38182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34405 : Forces 15 137 14 [1,3,0,13,9,10,8,12,11,0,6,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step34406 : Forces 15 137 14 [1,3,0,0,9,10,8,12,11,13,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step34407 : Forces 15 137 14 [1,3,0,0,9,10,8,12,11,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step27010 : Forces 15 137 13 [1,3,0,0,9,10,8,12,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34404⟩, step34405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34406⟩, True.intro⟩, step34407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27011 : Forces 15 137 13 [1,3,0,0,9,10,8,0,11,12,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step27012 : Forces 15 137 13 [1,3,0,0,9,10,8,0,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step15206 : Forces 15 137 12 [1,3,0,0,9,10,8,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27008⟩, step27009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27010⟩, True.intro⟩, step27011⟩, True.intro⟩, step27012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15207 : Forces 15 137 12 [1,3,0,0,9,10,8,0,0,11,6,0,5,2] [] Required := by
  refine priced 10001 [(43,p 0xe9cc58e628eae5a0e290612828f34518828c2),(799,p 0xe9cc58e628cae520e250610828f34518828c2),(87,p 0xe9cc58e628bae520e250610828d2c418820c2),(129,p 0x1d318b2a99083891c318818c2),(195,p 0x318c2642101c318818c2)] ?_
  decide +kernel

theorem step15208 : Forces 15 137 12 [1,3,0,0,9,10,8,0,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step6493 : Forces 15 137 11 [1,3,0,0,9,10,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15203⟩, step15204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15205⟩, step15206⟩, step15207⟩, True.intro⟩, step15208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15209 : Forces 15 137 12 [1,3,0,0,9,0,8,10,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c990628f34518828c2),(2,p 0x1d398b2eb94940949c88e628d24418820c2),(2,p 0x1cc6155494a078c62891c318818c2)] ?_
  decide +kernel

theorem step15210 : Forces 15 137 12 [1,3,11,0,9,0,8,10,0,0,6,0,5,2] [] Required := by
  refine priced 9999 [(417,p 0xe9cc59d5cb4a0524e4c831478a41852082902),(416,p 0xe9cc59d5cb4a0524e4c831468a41852082902),(417,p 0xe9cc5975c94a04a4e44731458841842082102),(417,p 0x94a4318c)] ?_
  decide +kernel

theorem step15211 : Forces 15 137 12 [1,3,0,11,9,0,8,10,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d64b4a0524e4c8314398834518828c2),(1,p 0xe9cc5975ca4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step15212 : Forces 15 137 12 [1,3,0,0,9,11,8,10,0,0,6,0,5,2] [] Required := by
  refine priced 33 [(2,p 0xe9cc59d5cb4a0524e252612928f2c518828c2),(1,p 0x74e62ceae5a50292712930f2c518828c2),(1,p 0x3a73165d5252812938b24318818c2)] ?_
  decide +kernel

theorem step15213 : Forces 15 137 12 [1,3,0,0,9,0,8,10,11,0,6,0,5,2] [] Required := by
  refine priced 10001 [(543,p 0xe9cc59d2d4916a40a51c992628f2c518828c2),(310,p 0xe9cc59d2d4916a40a51c990628d2c518828c2),(310,p 0x3a73165cb52488e628b24418820c2),(77,p 0x3a73165ca52488e628b24318818c2),(155,p 0x631818c6)] ?_
  decide +kernel

theorem step15214 : Forces 15 137 12 [1,3,0,0,9,0,8,10,0,11,6,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0xe9cc58e628c96940a49c990628f34518828c2),(172,p 0xe9cc58e628b96940a49c990628d2c418820c2)] ?_
  decide +kernel

theorem step15215 : Forces 15 137 12 [1,3,0,0,9,0,8,10,0,0,6,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step6494 : Forces 15 137 11 [1,3,0,0,9,0,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15210⟩, step15211⟩, True.intro⟩, step15212⟩, True.intro⟩, True.intro⟩, step15213⟩, step15214⟩, True.intro⟩, step15215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15216 : Forces 15 137 12 [1,3,0,0,9,0,8,0,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step27013 : Forces 15 137 13 [1,3,11,0,9,0,8,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27014 : Forces 15 137 13 [1,3,11,12,9,0,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step34408 : Forces 15 137 14 [1,3,11,0,9,12,8,0,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34409 : Forces 15 137 14 [1,3,11,13,9,12,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step34410 : Forces 15 137 14 [1,3,11,0,9,12,8,13,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step34411 : Forces 15 137 14 [1,3,11,0,9,12,8,0,10,13,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step34412 : Forces 15 137 14 [1,3,11,0,9,12,8,0,10,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step27015 : Forces 15 137 13 [1,3,11,0,9,12,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34410⟩, True.intro⟩, step34411⟩, True.intro⟩, step34412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34413 : Forces 15 137 14 [1,3,11,0,9,0,8,12,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34414 : Forces 15 137 14 [1,3,11,13,9,0,8,12,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step34415 : Forces 15 137 14 [1,3,11,0,9,13,8,12,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step34416 : Forces 15 137 14 [1,3,11,0,9,0,8,12,10,13,6,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step34417 : Forces 15 137 14 [1,3,11,0,9,0,8,12,10,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step27016 : Forces 15 137 13 [1,3,11,0,9,0,8,12,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34414⟩, True.intro⟩, step34415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34416⟩, True.intro⟩, step34417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27017 : Forces 15 137 13 [1,3,11,0,9,0,8,0,10,12,6,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step27018 : Forces 15 137 13 [1,3,11,0,9,0,8,0,10,0,6,12,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x192d49264a0e3c731458a41842082102),(1428,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step15217 : Forces 15 137 12 [1,3,11,0,9,0,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27014⟩, True.intro⟩, step27015⟩, True.intro⟩, step27016⟩, True.intro⟩, step27017⟩, True.intro⟩, step27018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15218 : Forces 15 137 12 [1,3,0,11,9,0,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e4c8314398834518828c2),(1,p 0xe9cc5972d492a4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step27019 : Forces 15 137 13 [1,3,0,0,9,11,8,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34418 : Forces 15 137 14 [1,3,12,0,9,11,8,0,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34419 : Forces 15 137 14 [1,3,12,13,9,11,8,0,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step38183 : Forces 15 137 15 [1,3,12,0,9,11,8,13,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38184 : Forces 15 137 15 [1,3,12,14,9,11,8,13,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step38185 : Forces 15 137 15 [1,3,12,0,9,11,8,13,10,14,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step38186 : Forces 15 137 15 [1,3,12,0,9,11,8,13,10,0,6,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step34420 : Forces 15 137 14 [1,3,12,0,9,11,8,13,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38185⟩, True.intro⟩, step38186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34421 : Forces 15 137 14 [1,3,12,0,9,11,8,0,10,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34422 : Forces 15 137 14 [1,3,12,0,9,11,8,0,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step27020 : Forces 15 137 13 [1,3,12,0,9,11,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34420⟩, True.intro⟩, step34421⟩, True.intro⟩, step34422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27021 : Forces 15 137 13 [1,3,0,12,9,11,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step27022 : Forces 15 137 13 [1,3,0,0,9,11,8,12,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step27023 : Forces 15 137 13 [1,3,0,0,9,11,8,0,10,12,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step27024 : Forces 15 137 13 [1,3,0,0,9,11,8,0,10,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step15219 : Forces 15 137 12 [1,3,0,0,9,11,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27020⟩, step27021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27022⟩, True.intro⟩, step27023⟩, True.intro⟩, step27024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27025 : Forces 15 137 13 [1,3,0,0,9,0,8,11,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step34423 : Forces 15 137 14 [1,3,12,0,9,0,8,11,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34424 : Forces 15 137 14 [1,3,12,13,9,0,8,11,10,0,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step34425 : Forces 15 137 14 [1,3,12,0,9,13,8,11,10,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step34426 : Forces 15 137 14 [1,3,12,0,9,0,8,11,10,13,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step34427 : Forces 15 137 14 [1,3,12,0,9,0,8,11,10,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step27026 : Forces 15 137 13 [1,3,12,0,9,0,8,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34424⟩, True.intro⟩, step34425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34426⟩, True.intro⟩, step34427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27027 : Forces 15 137 13 [1,3,0,12,9,0,8,11,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step27028 : Forces 15 137 13 [1,3,0,0,9,12,8,11,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step27029 : Forces 15 137 13 [1,3,0,0,9,0,8,11,10,12,6,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc50c624990628f34518828c2),(434,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step27030 : Forces 15 137 13 [1,3,0,0,9,0,8,11,10,0,6,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step15220 : Forces 15 137 12 [1,3,0,0,9,0,8,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27026⟩, step27027⟩, True.intro⟩, step27028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27029⟩, True.intro⟩, step27030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15221 : Forces 15 137 12 [1,3,0,0,9,0,8,0,10,11,6,0,5,2] [] Required := by
  refine priced 42 [(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(2,p 0xe9cc58e62863125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628d2c518828c2)] ?_
  decide +kernel

theorem step15222 : Forces 15 137 12 [1,3,0,0,9,0,8,0,10,0,6,11,5,2] [] Required := by
  refine priced 10003 [(217,p 0x3a62925ca41c990628f34518828c2),(435,p 0x3a629254941c990628f2c518828c2),(218,p 0x3a5a9254941c88e628d2c518828c2),(652,p 0x2e52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step6495 : Forces 15 137 11 [1,3,0,0,9,0,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15217⟩, step15218⟩, True.intro⟩, step15219⟩, True.intro⟩, step15220⟩, True.intro⟩, step15221⟩, True.intro⟩, step15222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6496 : Forces 15 137 11 [1,3,0,0,9,0,8,0,0,10,6,0,5,2] [] Required := by
  refine priced 10004 [(138,p 0x1d398b1cc51d5cb41c992628f34518828c2),(759,p 0x1d398b1cc5195ca41c990628f34518828c2),(137,p 0xe98c59544841c78c62891c318818c2),(207,p 0x63184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step6497 : Forces 15 137 11 [1,3,0,0,9,0,8,0,0,0,6,10,5,2] [] Required := by
  refine priced 10001 [(811,p 0x7595ca41c990628f34518828c2),(270,p 0x5d54c841c78e628b24318818c2),(270,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step2655 : Forces 15 137 10 [1,3,0,0,9,0,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6491⟩, step6492⟩, True.intro⟩, step6493⟩, True.intro⟩, step6494⟩, step6495⟩, step6496⟩, True.intro⟩, step6497⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
