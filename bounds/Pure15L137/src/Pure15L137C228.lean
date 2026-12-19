import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1521 : Forces 15 137 9 [1,3,0,8,0,0,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ceb2baa9a2394834518828c2),(1,p 0x74e62cbaeaa689e314824418820c2)] ?_
  decide +kernel

theorem step2634 : Forces 15 137 10 [1,3,0,0,8,0,0,0,0,0,6,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x74e62ceb2baa990628f34518828c2),(2,p 0x74e62cbaeaa688e628d24418820c2),(2,p 0xe630aaa9a278c62891c318818c2)] ?_
  decide +kernel

theorem step2635 : Forces 15 137 10 [1,3,9,0,8,0,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x3a73167595d54c831478c41852082902),(1,p 0x3a731675755344831468a41852082902),(1,p 0xc630aa689e318c),(2,p 0x2689e318c)] ?_
  decide +kernel

theorem step2636 : Forces 15 137 10 [1,3,0,9,8,0,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a73167595d54c8314398834518828c2),(1,p 0x3a73165d7553447314318824418820c2)] ?_
  decide +kernel

theorem step6418 : Forces 15 137 11 [1,3,0,0,8,9,0,0,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595d524e610728f34518828c2),(2,p 0x3a73165d755320e60e728d24418820c2),(2,p 0x398c2aaa688e73091c318818c2)] ?_
  decide +kernel

theorem step6419 : Forces 15 137 11 [1,3,10,0,8,9,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x1d398b3adaea92730939478c41862083102),(1,p 0x1d398b3acaea92730939478c41862083102),(1,p 0x1d398b3abae992730839468a41852082902),(1,p 0x1d398b2eba6990730739458841842082102),(4,p 0x318c2a9a239ce)] ?_
  decide +kernel

theorem step6420 : Forces 15 137 11 [1,3,0,10,8,9,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x1d398b3aeaeb94730939439c834618830c2),(91,p 0x1d398b3acaeb92730939439c834618830c2),(91,p 0x1d398b3acaea92730839439c834518828c2),(363,p 0xe9cc59d5d74c939841ca2c518828c2),(91,p 0xe9cc5975d54c839839ca24418820c2),(273,p 0xe9cc5975d34c839839ca24418820c2),(91,p 0xe9cc5975d34c839839ca24318818c2)] ?_
  decide +kernel

theorem step14985 : Forces 15 137 12 [1,3,0,0,8,9,10,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e250610828f34518828c2),(2,p 0xe9cc5975d5250710830d24418820c2),(2,p 0xe630aaa99083891c318818c2)] ?_
  decide +kernel

theorem step26610 : Forces 15 137 13 [1,3,11,0,8,9,10,0,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d657290712830841478c41852082902),(2,p 0x74e62cbaea92838841868841842082102),(2,p 0x73185554c841c2108)] ?_
  decide +kernel

theorem step26611 : Forces 15 137 13 [1,3,11,12,8,9,10,0,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step33935 : Forces 15 137 14 [1,3,11,0,8,9,10,12,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step33936 : Forces 15 137 14 [1,3,11,13,8,9,10,12,0,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step41782 : Forces 15 137 17 [1,3,11,0,8,9,10,12,13,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41783 : Forces 15 137 17 [1,3,11,16,8,9,10,12,13,0,6,0,5,2] [] Required := by
  refine collision 2 5 6 9 35 ?_
  decide +kernel

theorem step41784 : Forces 15 137 17 [1,3,11,0,8,9,10,12,13,16,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step41785 : Forces 15 137 17 [1,3,11,0,8,9,10,12,13,0,6,16,5,2] [] Required := by
  refine collision 4 7 10 13 27 ?_
  decide +kernel

theorem step40130 : Forces 15 137 16 [1,3,11,0,8,9,10,12,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41784⟩, True.intro⟩, step41785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37987 : Forces 15 137 15 [1,3,11,0,8,9,10,12,13,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40130
  decide +kernel

theorem step33937 : Forces 15 137 14 [1,3,11,0,8,9,10,12,13,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37987
  decide +kernel

theorem step33938 : Forces 15 137 14 [1,3,11,0,8,9,10,12,0,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step33939 : Forces 15 137 14 [1,3,11,0,8,9,10,12,0,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step26612 : Forces 15 137 13 [1,3,11,0,8,9,10,12,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33937⟩, step33938⟩, True.intro⟩, step33939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33940 : Forces 15 137 14 [1,3,11,0,8,9,10,0,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step33941 : Forces 15 137 14 [1,3,11,13,8,9,10,0,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step41786 : Forces 15 137 17 [1,3,11,0,8,9,10,13,12,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41787 : Forces 15 137 17 [1,3,11,16,8,9,10,13,12,0,6,0,5,2] [] Required := by
  refine collision 2 5 6 9 35 ?_
  decide +kernel

theorem step42541 : Forces 15 137 19 [1,3,11,0,8,9,10,13,12,16,6,0,5,2] [18] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42542 : Forces 15 137 19 [1,3,11,18,8,9,10,13,12,16,6,0,5,2] [] Required := by
  refine collision 0 5 7 10 41 ?_
  decide +kernel

theorem step42543 : Forces 15 137 19 [1,3,11,0,8,9,10,13,12,16,6,18,5,2] [] Required := by
  refine collision 7 9 11 14 25 ?_
  decide +kernel

theorem step42420 : Forces 15 137 18 [1,3,11,0,8,9,10,13,12,16,6,0,5,2] [] Required := by
  refine splitGap ?_ step42541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41788 : Forces 15 137 17 [1,3,11,0,8,9,10,13,12,16,6,0,5,2] [] Required := by
  refine advance 4 6 ?_ step42420
  decide +kernel

theorem step41789 : Forces 15 137 17 [1,3,11,0,8,9,10,13,12,0,6,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step40131 : Forces 15 137 16 [1,3,11,0,8,9,10,13,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41788⟩, True.intro⟩, step41789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37988 : Forces 15 137 15 [1,3,11,0,8,9,10,13,12,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40131
  decide +kernel

theorem step33942 : Forces 15 137 14 [1,3,11,0,8,9,10,13,12,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37988
  decide +kernel

theorem step33943 : Forces 15 137 14 [1,3,11,0,8,9,10,0,12,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step33944 : Forces 15 137 14 [1,3,11,0,8,9,10,0,12,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step26613 : Forces 15 137 13 [1,3,11,0,8,9,10,0,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33942⟩, True.intro⟩, step33943⟩, True.intro⟩, step33944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26614 : Forces 15 137 13 [1,3,11,0,8,9,10,0,0,12,6,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c7314657290712830841478c41852082902),(1,p 0x318c264210)] ?_
  decide +kernel

theorem step26615 : Forces 15 137 13 [1,3,11,0,8,9,10,0,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14986 : Forces 15 137 12 [1,3,11,0,8,9,10,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26612⟩, step26613⟩, step26614⟩, True.intro⟩, step26615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14987 : Forces 15 137 12 [1,3,0,11,8,9,10,0,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step26616 : Forces 15 137 13 [1,3,0,0,8,9,10,11,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e62ceb25a50292712930f34518828c2),(2,p 0x3a73165d7292812938d24418820c2),(2,p 0x398c2aa9294091c318818c2)] ?_
  decide +kernel

theorem step33945 : Forces 15 137 14 [1,3,12,0,8,9,10,11,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step33946 : Forces 15 137 14 [1,3,12,13,8,9,10,11,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step37989 : Forces 15 137 15 [1,3,12,0,8,9,10,11,13,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37990 : Forces 15 137 15 [1,3,12,14,8,9,10,11,13,0,6,0,5,2] [] Required := by
  refine collision 2 5 6 9 34 ?_
  decide +kernel

theorem step37991 : Forces 15 137 15 [1,3,12,0,8,9,10,11,13,14,6,0,5,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step37992 : Forces 15 137 15 [1,3,12,0,8,9,10,11,13,0,6,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step33947 : Forces 15 137 14 [1,3,12,0,8,9,10,11,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step37989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37991⟩, True.intro⟩, step37992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33948 : Forces 15 137 14 [1,3,12,0,8,9,10,11,0,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step33949 : Forces 15 137 14 [1,3,12,0,8,9,10,11,0,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step26617 : Forces 15 137 13 [1,3,12,0,8,9,10,11,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33947⟩, step33948⟩, True.intro⟩, step33949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26618 : Forces 15 137 13 [1,3,0,12,8,9,10,11,0,0,6,0,5,2] [] Required := by
  refine priced 10000 [(91,p 0x3a731675d2d281493894984a4a34618830c2),(454,p 0x3a73167592d281493894984a4a34518828c2),(182,p 0x1d398b3ac94940a49c4a4c2c518828c2),(182,p 0xe9cc5995ca4a04a4e2c518828c2),(182,p 0x74c62cbaa4a501c318818c2),(182,p 0xe630aaa4a501c318818c2)] ?_
  decide +kernel

theorem step33950 : Forces 15 137 14 [1,3,0,0,8,9,10,11,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step33951 : Forces 15 137 14 [1,3,13,0,8,9,10,11,12,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step33952 : Forces 15 137 14 [1,3,0,13,8,9,10,11,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step33953 : Forces 15 137 14 [1,3,0,0,8,9,10,11,12,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step33954 : Forces 15 137 14 [1,3,0,0,8,9,10,11,12,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step26619 : Forces 15 137 13 [1,3,0,0,8,9,10,11,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33951⟩, step33952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33953⟩, True.intro⟩, step33954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26620 : Forces 15 137 13 [1,3,0,0,8,9,10,11,0,12,6,0,5,2] [] Required := by
  refine priced 9999 [(141,p 0x74e62c731474b4a05a4e292612928f34618830c2),(704,p 0x3a7316398a325a50292712930f34518828c2),(211,p 0x74e62cb92940b1c318818c2)] ?_
  decide +kernel

theorem step26621 : Forces 15 137 13 [1,3,0,0,8,9,10,11,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14988 : Forces 15 137 12 [1,3,0,0,8,9,10,11,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26617⟩, step26618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26619⟩, step26620⟩, True.intro⟩, step26621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26622 : Forces 15 137 13 [1,3,0,0,8,9,10,0,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step33955 : Forces 15 137 14 [1,3,12,0,8,9,10,0,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step33956 : Forces 15 137 14 [1,3,12,13,8,9,10,0,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step37993 : Forces 15 137 15 [1,3,12,0,8,9,10,13,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37994 : Forces 15 137 15 [1,3,12,14,8,9,10,13,11,0,6,0,5,2] [] Required := by
  refine collision 2 5 6 9 34 ?_
  decide +kernel

theorem step37995 : Forces 15 137 15 [1,3,12,0,8,9,10,13,11,14,6,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0x1d398b1cc50e62478c41862083102),(323,p 0xe9cc58c62858841842082102)] ?_
  decide +kernel

theorem step37996 : Forces 15 137 15 [1,3,12,0,8,9,10,13,11,0,6,14,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step33957 : Forces 15 137 14 [1,3,12,0,8,9,10,13,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step37993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37995⟩, True.intro⟩, step37996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33958 : Forces 15 137 14 [1,3,12,0,8,9,10,0,11,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step33959 : Forces 15 137 14 [1,3,12,0,8,9,10,0,11,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step26623 : Forces 15 137 13 [1,3,12,0,8,9,10,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33957⟩, True.intro⟩, step33958⟩, True.intro⟩, step33959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26624 : Forces 15 137 13 [1,3,0,12,8,9,10,0,11,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step33960 : Forces 15 137 14 [1,3,0,0,8,9,10,12,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step33961 : Forces 15 137 14 [1,3,13,0,8,9,10,12,11,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step33962 : Forces 15 137 14 [1,3,0,13,8,9,10,12,11,0,6,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step33963 : Forces 15 137 14 [1,3,0,0,8,9,10,12,11,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step33964 : Forces 15 137 14 [1,3,0,0,8,9,10,12,11,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step26625 : Forces 15 137 13 [1,3,0,0,8,9,10,12,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33961⟩, step33962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33963⟩, True.intro⟩, step33964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26626 : Forces 15 137 13 [1,3,0,0,8,9,10,0,11,12,6,0,5,2] [] Required := by
  refine priced 40 [(3,p 0x74e62c731439892e5a0e290612828f34618830c2),(1,p 0x1d318b1084091c318818c2)] ?_
  decide +kernel

theorem step26627 : Forces 15 137 13 [1,3,0,0,8,9,10,0,11,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14989 : Forces 15 137 12 [1,3,0,0,8,9,10,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26623⟩, step26624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26625⟩, True.intro⟩, step26626⟩, True.intro⟩, step26627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14990 : Forces 15 137 12 [1,3,0,0,8,9,10,0,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step14991 : Forces 15 137 12 [1,3,0,0,8,9,10,0,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step6421 : Forces 15 137 11 [1,3,0,0,8,9,10,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step14985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14986⟩, step14987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14988⟩, step14989⟩, step14990⟩, True.intro⟩, step14991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14992 : Forces 15 137 12 [1,3,0,0,8,9,0,10,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26628 : Forces 15 137 13 [1,3,11,0,8,9,0,10,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step26629 : Forces 15 137 13 [1,3,11,12,8,9,0,10,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step33965 : Forces 15 137 14 [1,3,11,0,8,9,12,10,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step33966 : Forces 15 137 14 [1,3,11,13,8,9,12,10,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step41790 : Forces 15 137 17 [1,3,11,0,8,9,12,10,13,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41791 : Forces 15 137 17 [1,3,11,16,8,9,12,10,13,0,6,0,5,2] [] Required := by
  refine collision 2 5 6 9 35 ?_
  decide +kernel

theorem step41792 : Forces 15 137 17 [1,3,11,0,8,9,12,10,13,16,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step41793 : Forces 15 137 17 [1,3,11,0,8,9,12,10,13,0,6,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step40132 : Forces 15 137 16 [1,3,11,0,8,9,12,10,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41792⟩, True.intro⟩, step41793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37997 : Forces 15 137 15 [1,3,11,0,8,9,12,10,13,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40132
  decide +kernel

theorem step33967 : Forces 15 137 14 [1,3,11,0,8,9,12,10,13,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37997
  decide +kernel

theorem step33968 : Forces 15 137 14 [1,3,11,0,8,9,12,10,0,13,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d2812938949868a41852082902),(1,p 0x4a52)] ?_
  decide +kernel

theorem step33969 : Forces 15 137 14 [1,3,11,0,8,9,12,10,0,0,6,13,5,2] [] Required := by
  refine priced 10001 [(1429,p 0x5d52528162106),(1428,p 0x5d32528162106),(1429,p 0x154c94a02108)] ?_
  decide +kernel

theorem step26630 : Forces 15 137 13 [1,3,11,0,8,9,12,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33967⟩, step33968⟩, True.intro⟩, step33969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33970 : Forces 15 137 14 [1,3,11,0,8,9,0,10,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step33971 : Forces 15 137 14 [1,3,11,13,8,9,0,10,12,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step33972 : Forces 15 137 14 [1,3,11,0,8,9,13,10,12,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step33973 : Forces 15 137 14 [1,3,11,0,8,9,0,10,12,13,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xe9cc58e628a92730839468c41852082902),(1,p 0xc63039ce)] ?_
  decide +kernel

theorem step33974 : Forces 15 137 14 [1,3,11,0,8,9,0,10,12,0,6,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step26631 : Forces 15 137 13 [1,3,11,0,8,9,0,10,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33971⟩, True.intro⟩, True.intro⟩, step33972⟩, True.intro⟩, True.intro⟩, step33973⟩, True.intro⟩, step33974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26632 : Forces 15 137 13 [1,3,11,0,8,9,0,10,0,12,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731464b4a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step26633 : Forces 15 137 13 [1,3,11,0,8,9,0,10,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step14993 : Forces 15 137 12 [1,3,11,0,8,9,0,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26629⟩, True.intro⟩, True.intro⟩, step26630⟩, True.intro⟩, step26631⟩, step26632⟩, True.intro⟩, step26633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14994 : Forces 15 137 12 [1,3,0,11,8,9,0,10,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d64b4a0a92730839439c834518828c2),(1,p 0x74e62cbae52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step26634 : Forces 15 137 13 [1,3,0,0,8,9,11,10,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e62ceb25a50292712930f34518828c2),(2,p 0x3a73165d7292812938d24418820c2),(2,p 0x398c2aa9294091c318818c2)] ?_
  decide +kernel

theorem step33975 : Forces 15 137 14 [1,3,12,0,8,9,11,10,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step33976 : Forces 15 137 14 [1,3,12,13,8,9,11,10,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step37998 : Forces 15 137 15 [1,3,12,0,8,9,11,10,13,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37999 : Forces 15 137 15 [1,3,12,14,8,9,11,10,13,0,6,0,5,2] [] Required := by
  refine collision 2 5 6 9 34 ?_
  decide +kernel

theorem step38000 : Forces 15 137 15 [1,3,12,0,8,9,11,10,13,14,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step38001 : Forces 15 137 15 [1,3,12,0,8,9,11,10,13,0,6,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step33977 : Forces 15 137 14 [1,3,12,0,8,9,11,10,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step37998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38000⟩, True.intro⟩, step38001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33978 : Forces 15 137 14 [1,3,12,0,8,9,11,10,0,13,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d2814938949868a41852082902)] ?_
  decide +kernel

theorem step33979 : Forces 15 137 14 [1,3,12,0,8,9,11,10,0,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step26635 : Forces 15 137 13 [1,3,12,0,8,9,11,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33977⟩, step33978⟩, True.intro⟩, step33979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26636 : Forces 15 137 13 [1,3,0,12,8,9,11,10,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step33980 : Forces 15 137 14 [1,3,0,0,8,9,11,10,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step33981 : Forces 15 137 14 [1,3,13,0,8,9,11,10,12,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step33982 : Forces 15 137 14 [1,3,0,13,8,9,11,10,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step33983 : Forces 15 137 14 [1,3,0,0,8,9,11,10,12,13,6,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x3a7316398a18c48f34518828c2),(434,p 0x1cc6091c318818c2)] ?_
  decide +kernel

theorem step33984 : Forces 15 137 14 [1,3,0,0,8,9,11,10,12,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step26637 : Forces 15 137 13 [1,3,0,0,8,9,11,10,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33981⟩, step33982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33983⟩, True.intro⟩, step33984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26638 : Forces 15 137 13 [1,3,0,0,8,9,11,10,0,12,6,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x3a7316398a325a50292712930f34518828c2),(1,p 0x3a7316398a325a50292712930d2c518828c2)] ?_
  decide +kernel

theorem step26639 : Forces 15 137 13 [1,3,0,0,8,9,11,10,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step14995 : Forces 15 137 12 [1,3,0,0,8,9,11,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26635⟩, step26636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26637⟩, step26638⟩, True.intro⟩, step26639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26640 : Forces 15 137 13 [1,3,0,0,8,9,0,10,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step33985 : Forces 15 137 14 [1,3,12,0,8,9,0,10,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step33986 : Forces 15 137 14 [1,3,12,13,8,9,0,10,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step38002 : Forces 15 137 15 [1,3,12,0,8,9,13,10,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38003 : Forces 15 137 15 [1,3,12,14,8,9,13,10,11,0,6,0,5,2] [] Required := by
  refine collision 2 5 6 9 34 ?_
  decide +kernel

theorem step38004 : Forces 15 137 15 [1,3,12,0,8,9,13,10,11,14,6,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0x1d398b1cc50e62478c41862083102),(323,p 0xe9cc58c62858841842082102)] ?_
  decide +kernel

theorem step38005 : Forces 15 137 15 [1,3,12,0,8,9,13,10,11,0,6,14,5,2] [] Required := by
  refine collision 7 9 11 14 21 ?_
  decide +kernel

theorem step33987 : Forces 15 137 14 [1,3,12,0,8,9,13,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38004⟩, True.intro⟩, step38005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33988 : Forces 15 137 14 [1,3,12,0,8,9,0,10,11,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step33989 : Forces 15 137 14 [1,3,12,0,8,9,0,10,11,0,6,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step26641 : Forces 15 137 13 [1,3,12,0,8,9,0,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33986⟩, True.intro⟩, True.intro⟩, step33987⟩, True.intro⟩, True.intro⟩, step33988⟩, True.intro⟩, step33989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26642 : Forces 15 137 13 [1,3,0,12,8,9,0,10,11,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a92730839439c834518828c2),(1,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step26643 : Forces 15 137 13 [1,3,0,0,8,9,12,10,11,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step26644 : Forces 15 137 13 [1,3,0,0,8,9,0,10,11,12,6,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step26645 : Forces 15 137 13 [1,3,0,0,8,9,0,10,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step14996 : Forces 15 137 12 [1,3,0,0,8,9,0,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26641⟩, step26642⟩, True.intro⟩, True.intro⟩, step26643⟩, True.intro⟩, True.intro⟩, step26644⟩, True.intro⟩, step26645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14997 : Forces 15 137 12 [1,3,0,0,8,9,0,10,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step14998 : Forces 15 137 12 [1,3,0,0,8,9,0,10,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step6422 : Forces 15 137 11 [1,3,0,0,8,9,0,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step14992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14993⟩, step14994⟩, True.intro⟩, True.intro⟩, step14995⟩, True.intro⟩, step14996⟩, step14997⟩, True.intro⟩, step14998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14999 : Forces 15 137 12 [1,3,0,0,8,9,0,0,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step26646 : Forces 15 137 13 [1,3,11,0,8,9,0,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step26647 : Forces 15 137 13 [1,3,11,12,8,9,0,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step33990 : Forces 15 137 14 [1,3,11,0,8,9,12,0,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step33991 : Forces 15 137 14 [1,3,11,13,8,9,12,0,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step41794 : Forces 15 137 17 [1,3,11,0,8,9,12,13,10,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41795 : Forces 15 137 17 [1,3,11,16,8,9,12,13,10,0,6,0,5,2] [] Required := by
  refine collision 2 5 6 9 35 ?_
  decide +kernel

theorem step41796 : Forces 15 137 17 [1,3,11,0,8,9,12,13,10,16,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d398b1cc50e62478c41862083102)] ?_
  decide +kernel

theorem step41797 : Forces 15 137 17 [1,3,11,0,8,9,12,13,10,0,6,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step40133 : Forces 15 137 16 [1,3,11,0,8,9,12,13,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41796⟩, True.intro⟩, step41797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38006 : Forces 15 137 15 [1,3,11,0,8,9,12,13,10,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40133
  decide +kernel

theorem step33992 : Forces 15 137 14 [1,3,11,0,8,9,12,13,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38006
  decide +kernel

theorem step33993 : Forces 15 137 14 [1,3,11,0,8,9,12,0,10,13,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step33994 : Forces 15 137 14 [1,3,11,0,8,9,12,0,10,0,6,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step26648 : Forces 15 137 13 [1,3,11,0,8,9,12,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33992⟩, True.intro⟩, step33993⟩, True.intro⟩, step33994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33995 : Forces 15 137 14 [1,3,11,0,8,9,0,12,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step33996 : Forces 15 137 14 [1,3,11,13,8,9,0,12,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step33997 : Forces 15 137 14 [1,3,11,0,8,9,13,12,10,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step33998 : Forces 15 137 14 [1,3,11,0,8,9,0,12,10,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step33999 : Forces 15 137 14 [1,3,11,0,8,9,0,12,10,0,6,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step26649 : Forces 15 137 13 [1,3,11,0,8,9,0,12,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33996⟩, True.intro⟩, True.intro⟩, step33997⟩, True.intro⟩, True.intro⟩, step33998⟩, True.intro⟩, step33999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26650 : Forces 15 137 13 [1,3,11,0,8,9,0,0,10,12,6,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e62c731439892ea92730939478c41862083102),(370,p 0x1cc6134473982108)] ?_
  decide +kernel

theorem step26651 : Forces 15 137 13 [1,3,11,0,8,9,0,0,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step15000 : Forces 15 137 12 [1,3,11,0,8,9,0,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26647⟩, True.intro⟩, True.intro⟩, step26648⟩, step26649⟩, True.intro⟩, step26650⟩, True.intro⟩, step26651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15001 : Forces 15 137 12 [1,3,0,11,8,9,0,0,10,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492ea92730839439c834518828c2),(1,p 0x74e62cb96a4954c839839ca24418820c2)] ?_
  decide +kernel

theorem step26652 : Forces 15 137 13 [1,3,0,0,8,9,11,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34000 : Forces 15 137 14 [1,3,12,0,8,9,11,0,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34001 : Forces 15 137 14 [1,3,12,13,8,9,11,0,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step38007 : Forces 15 137 15 [1,3,12,0,8,9,11,13,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38008 : Forces 15 137 15 [1,3,12,14,8,9,11,13,10,0,6,0,5,2] [] Required := by
  refine collision 2 5 6 9 34 ?_
  decide +kernel

theorem step38009 : Forces 15 137 15 [1,3,12,0,8,9,11,13,10,14,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step38010 : Forces 15 137 15 [1,3,12,0,8,9,11,13,10,0,6,14,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step34002 : Forces 15 137 14 [1,3,12,0,8,9,11,13,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38009⟩, True.intro⟩, step38010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34003 : Forces 15 137 14 [1,3,12,0,8,9,11,0,10,13,6,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step34004 : Forces 15 137 14 [1,3,12,0,8,9,11,0,10,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step26653 : Forces 15 137 13 [1,3,12,0,8,9,11,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34002⟩, True.intro⟩, step34003⟩, True.intro⟩, step34004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26654 : Forces 15 137 13 [1,3,0,12,8,9,11,0,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step34005 : Forces 15 137 14 [1,3,0,0,8,9,11,12,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step34006 : Forces 15 137 14 [1,3,13,0,8,9,11,12,10,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step34007 : Forces 15 137 14 [1,3,0,13,8,9,11,12,10,0,6,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step34008 : Forces 15 137 14 [1,3,0,0,8,9,11,12,10,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step34009 : Forces 15 137 14 [1,3,0,0,8,9,11,12,10,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step26655 : Forces 15 137 13 [1,3,0,0,8,9,11,12,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34006⟩, step34007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34008⟩, True.intro⟩, step34009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26656 : Forces 15 137 13 [1,3,0,0,8,9,11,0,10,12,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step26657 : Forces 15 137 13 [1,3,0,0,8,9,11,0,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step15002 : Forces 15 137 12 [1,3,0,0,8,9,11,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26653⟩, step26654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26655⟩, True.intro⟩, step26656⟩, True.intro⟩, step26657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26658 : Forces 15 137 13 [1,3,0,0,8,9,0,11,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step34010 : Forces 15 137 14 [1,3,12,0,8,9,0,11,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34011 : Forces 15 137 14 [1,3,12,13,8,9,0,11,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step38011 : Forces 15 137 15 [1,3,12,0,8,9,13,11,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38012 : Forces 15 137 15 [1,3,12,14,8,9,13,11,10,0,6,0,5,2] [] Required := by
  refine collision 2 5 6 9 34 ?_
  decide +kernel

theorem step38013 : Forces 15 137 15 [1,3,12,0,8,9,13,11,10,14,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step38014 : Forces 15 137 15 [1,3,12,0,8,9,13,11,10,0,6,14,5,2] [] Required := by
  refine collision 7 9 11 14 21 ?_
  decide +kernel

theorem step34012 : Forces 15 137 14 [1,3,12,0,8,9,13,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38013⟩, True.intro⟩, step38014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34013 : Forces 15 137 14 [1,3,12,0,8,9,0,11,10,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34014 : Forces 15 137 14 [1,3,12,0,8,9,0,11,10,0,6,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step26659 : Forces 15 137 13 [1,3,12,0,8,9,0,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34011⟩, True.intro⟩, True.intro⟩, step34012⟩, True.intro⟩, True.intro⟩, step34013⟩, True.intro⟩, step34014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26660 : Forces 15 137 13 [1,3,0,12,8,9,0,11,10,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a92730839439c834518828c2),(1,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step26661 : Forces 15 137 13 [1,3,0,0,8,9,12,11,10,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step26662 : Forces 15 137 13 [1,3,0,0,8,9,0,11,10,12,6,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step26663 : Forces 15 137 13 [1,3,0,0,8,9,0,11,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step15003 : Forces 15 137 12 [1,3,0,0,8,9,0,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26659⟩, step26660⟩, True.intro⟩, True.intro⟩, step26661⟩, True.intro⟩, True.intro⟩, step26662⟩, True.intro⟩, step26663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15004 : Forces 15 137 12 [1,3,0,0,8,9,0,0,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step15005 : Forces 15 137 12 [1,3,0,0,8,9,0,0,10,0,6,11,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step6423 : Forces 15 137 11 [1,3,0,0,8,9,0,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step14999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15000⟩, step15001⟩, True.intro⟩, True.intro⟩, step15002⟩, step15003⟩, True.intro⟩, step15004⟩, True.intro⟩, step15005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6424 : Forces 15 137 11 [1,3,0,0,8,9,0,0,0,10,6,0,5,2] [] Required := by
  refine priced 10002 [(73,p 0x1d398b1cc51d75728e612728f34618830c2),(753,p 0x1d398b1cc5195d524e610728f34518828c2),(110,p 0x1d398b1cc5195d320e610728d2c418820c2),(275,p 0xc6309a239ce1c318818c2)] ?_
  decide +kernel

theorem step6425 : Forces 15 137 11 [1,3,0,0,8,9,0,0,0,0,6,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step2637 : Forces 15 137 10 [1,3,0,0,8,9,0,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6419⟩, step6420⟩, True.intro⟩, True.intro⟩, step6421⟩, step6422⟩, step6423⟩, step6424⟩, True.intro⟩, step6425⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
