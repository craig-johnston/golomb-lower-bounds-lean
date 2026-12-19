import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37778 : Forces 14 118 11 [1,7,0,4,0,0,9,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37779 : Forces 14 118 11 [1,7,10,4,0,0,9,0,6,0,0,3,2] [] Required := by
  refine priced 73 [(1,p 0x6db35492e520e4cf1ca40c51852882942),(4,p 0x6db35492a520e4cf1ca40c51852882942),(1,p 0x1b6cd524a9483933c52902946),(6,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step37780 : Forces 14 118 11 [1,7,0,4,10,0,9,0,6,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6db35492a520e4c8314398834518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step71196 : Forces 14 118 12 [1,7,0,4,0,10,9,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step71197 : Forces 14 118 12 [1,7,11,4,0,10,9,0,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step71198 : Forces 14 118 12 [1,7,0,4,11,10,9,0,6,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x36d9aa49729071283094144a083c618830c2),(2,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step117917 : Forces 14 118 13 [1,7,0,4,0,10,9,11,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117918 : Forces 14 118 13 [1,7,12,4,0,10,9,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step117919 : Forces 14 118 13 [1,7,0,4,12,10,9,11,6,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step117920 : Forces 14 118 13 [1,7,0,4,0,10,9,11,6,12,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad22d6822394834518828c2),(257,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step117921 : Forces 14 118 13 [1,7,0,4,0,10,9,11,6,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step71199 : Forces 14 118 12 [1,7,0,4,0,10,9,11,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step117917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117918⟩, True.intro⟩, step117919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117920⟩, step117921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71200 : Forces 14 118 12 [1,7,0,4,0,10,9,0,6,11,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x366ad435692a520e25061e394834518828c2),(208,p 0x366ad435692a520e25061e39482c418820c2),(625,p 0x366ad42d692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step117922 : Forces 14 118 13 [1,7,0,4,0,10,9,0,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117923 : Forces 14 118 13 [1,7,12,4,0,10,9,0,6,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117924 : Forces 14 118 13 [1,7,0,4,12,10,9,0,6,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152587 : Forces 14 118 14 [1,7,0,4,0,10,9,12,6,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152588 : Forces 14 118 14 [1,7,13,4,0,10,9,12,6,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step152589 : Forces 14 118 14 [1,7,0,4,13,10,9,12,6,0,11,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step152590 : Forces 14 118 14 [1,7,0,4,0,10,9,12,6,13,11,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step117925 : Forces 14 118 13 [1,7,0,4,0,10,9,12,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step152587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152588⟩, True.intro⟩, step152589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117926 : Forces 14 118 13 [1,7,0,4,0,10,9,0,6,12,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step71201 : Forces 14 118 12 [1,7,0,4,0,10,9,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step117922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117923⟩, True.intro⟩, step117924⟩, True.intro⟩, True.intro⟩, step117925⟩, True.intro⟩, step117926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37781 : Forces 14 118 11 [1,7,0,4,0,10,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step71196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71197⟩, True.intro⟩, step71198⟩, True.intro⟩, True.intro⟩, step71199⟩, True.intro⟩, step71200⟩, step71201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71202 : Forces 14 118 12 [1,7,0,4,0,0,9,10,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step71203 : Forces 14 118 12 [1,7,11,4,0,0,9,10,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step117927 : Forces 14 118 13 [1,7,0,4,11,0,9,10,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step117928 : Forces 14 118 13 [1,7,12,4,11,0,9,10,6,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step117929 : Forces 14 118 13 [1,7,0,4,11,12,9,10,6,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step117930 : Forces 14 118 13 [1,7,0,4,11,0,9,10,6,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step117931 : Forces 14 118 13 [1,7,0,4,11,0,9,10,6,0,12,3,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step71204 : Forces 14 118 12 [1,7,0,4,11,0,9,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step117927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117928⟩, True.intro⟩, True.intro⟩, step117929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117930⟩, step117931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117932 : Forces 14 118 13 [1,7,0,4,0,11,9,10,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117933 : Forces 14 118 13 [1,7,12,4,0,11,9,10,6,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step117934 : Forces 14 118 13 [1,7,0,4,12,11,9,10,6,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step117935 : Forces 14 118 13 [1,7,0,4,0,11,9,10,6,12,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad22d6822394834518828c2),(257,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step152591 : Forces 14 118 14 [1,7,0,4,0,11,9,10,6,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152592 : Forces 14 118 14 [1,7,13,4,0,11,9,10,6,0,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152593 : Forces 14 118 14 [1,7,0,4,13,11,9,10,6,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step152594 : Forces 14 118 14 [1,7,0,4,0,11,9,10,6,13,12,3,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step117936 : Forces 14 118 13 [1,7,0,4,0,11,9,10,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step152591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152592⟩, True.intro⟩, step152593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71205 : Forces 14 118 12 [1,7,0,4,0,11,9,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step117932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117933⟩, True.intro⟩, step117934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117935⟩, step117936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71206 : Forces 14 118 12 [1,7,0,4,0,0,9,10,6,11,0,3,2] [] Required := by
  refine priced 10002 [(637,p 0xd9ab50d5a49a239482c518828c2),(441,p 0xd9ab50c5a499e39482c418820c2),(49,p 0x6cd5a889a294824418820c2),(98,p 0xd5ac89a294824418820c2),(50,p 0xd5ac896294824418820c2)] ?_
  decide +kernel

theorem step71207 : Forces 14 118 12 [1,7,0,4,0,0,9,10,6,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step37782 : Forces 14 118 11 [1,7,0,4,0,0,9,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step71202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71203⟩, True.intro⟩, step71204⟩, step71205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71206⟩, step71207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37783 : Forces 14 118 11 [1,7,0,4,0,0,9,0,6,10,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad25ca41c9a2394834518828c2),(257,p 0x6cd5a86ad254a41c99e31482c418820c2),(256,p 0x10840631818c6)] ?_
  decide +kernel

theorem step71208 : Forces 14 118 12 [1,7,0,4,0,0,9,0,6,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step71209 : Forces 14 118 12 [1,7,11,4,0,0,9,0,6,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step71210 : Forces 14 118 12 [1,7,0,4,11,0,9,0,6,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117937 : Forces 14 118 13 [1,7,0,4,0,11,9,0,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117938 : Forces 14 118 13 [1,7,12,4,0,11,9,0,6,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step117939 : Forces 14 118 13 [1,7,0,4,12,11,9,0,6,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2)] ?_
  decide +kernel

theorem step169613 : Forces 14 118 15 [1,7,0,4,0,11,9,12,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169614 : Forces 14 118 15 [1,7,14,4,0,11,9,12,6,0,10,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step169615 : Forces 14 118 15 [1,7,0,4,14,11,9,12,6,0,10,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step169616 : Forces 14 118 15 [1,7,0,4,0,11,9,12,6,14,10,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step152595 : Forces 14 118 14 [1,7,0,4,0,11,9,12,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step169613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169614⟩, True.intro⟩, step169615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117940 : Forces 14 118 13 [1,7,0,4,0,11,9,12,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152595
  decide +kernel

theorem step117941 : Forces 14 118 13 [1,7,0,4,0,11,9,0,6,12,10,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step71211 : Forces 14 118 12 [1,7,0,4,0,11,9,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step117937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117938⟩, True.intro⟩, step117939⟩, True.intro⟩, True.intro⟩, step117940⟩, True.intro⟩, step117941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117942 : Forces 14 118 13 [1,7,0,4,0,0,9,11,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117943 : Forces 14 118 13 [1,7,12,4,0,0,9,11,6,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step169617 : Forces 14 118 15 [1,7,0,4,12,0,9,11,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step169618 : Forces 14 118 15 [1,7,14,4,12,0,9,11,6,0,10,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step169619 : Forces 14 118 15 [1,7,0,4,12,14,9,11,6,0,10,3,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step169620 : Forces 14 118 15 [1,7,0,4,12,0,9,11,6,14,10,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step152596 : Forces 14 118 14 [1,7,0,4,12,0,9,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step169617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169618⟩, True.intro⟩, True.intro⟩, step169619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117944 : Forces 14 118 13 [1,7,0,4,12,0,9,11,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152596
  decide +kernel

theorem step169621 : Forces 14 118 15 [1,7,0,4,0,12,9,11,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169622 : Forces 14 118 15 [1,7,14,4,0,12,9,11,6,0,10,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step169623 : Forces 14 118 15 [1,7,0,4,14,12,9,11,6,0,10,3,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step169624 : Forces 14 118 15 [1,7,0,4,0,12,9,11,6,14,10,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step152597 : Forces 14 118 14 [1,7,0,4,0,12,9,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step169621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169622⟩, True.intro⟩, step169623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117945 : Forces 14 118 13 [1,7,0,4,0,12,9,11,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152597
  decide +kernel

theorem step117946 : Forces 14 118 13 [1,7,0,4,0,0,9,11,6,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step71212 : Forces 14 118 12 [1,7,0,4,0,0,9,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step117942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117943⟩, True.intro⟩, step117944⟩, step117945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71213 : Forces 14 118 12 [1,7,0,4,0,0,9,0,6,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37784 : Forces 14 118 11 [1,7,0,4,0,0,9,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step71208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71209⟩, True.intro⟩, step71210⟩, step71211⟩, True.intro⟩, step71212⟩, True.intro⟩, step71213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20366 : Forces 14 118 10 [1,7,0,4,0,0,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step37778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37779⟩, True.intro⟩, step37780⟩, step37781⟩, True.intro⟩, step37782⟩, True.intro⟩, step37783⟩, step37784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37785 : Forces 14 118 11 [1,7,0,4,0,0,0,9,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step37786 : Forces 14 118 11 [1,7,10,4,0,0,0,9,6,0,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0x6db2d4914a41344d18a40c51852882942),(527,p 0x1b6ca52452904d13452902946),(526,p 0x1b54a52452904d13452902946),(526,p 0x1b54a52452904cf2c52902946)] ?_
  decide +kernel

theorem step37787 : Forces 14 118 11 [1,7,0,4,10,0,0,9,6,0,0,3,2] [] Required := by
  refine priced 10003 [(103,p 0x6db35491aa4154c931449883c618830c2),(769,p 0x6db354916a4154c8314398834518828c2),(102,p 0x36a94a4933c631431882c418820c2),(257,p 0x6ad63c631818c6)] ?_
  decide +kernel

theorem step71214 : Forces 14 118 12 [1,7,0,4,0,10,0,9,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step71215 : Forces 14 118 12 [1,7,11,4,0,10,0,9,6,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step71216 : Forces 14 118 12 [1,7,0,4,11,10,0,9,6,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step117947 : Forces 14 118 13 [1,7,0,4,0,10,11,9,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117948 : Forces 14 118 13 [1,7,12,4,0,10,11,9,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step117949 : Forces 14 118 13 [1,7,0,4,12,10,11,9,6,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step117950 : Forces 14 118 13 [1,7,0,4,0,10,11,9,6,12,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad22d6822394834518828c2),(257,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step117951 : Forces 14 118 13 [1,7,0,4,0,10,11,9,6,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step71217 : Forces 14 118 12 [1,7,0,4,0,10,11,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step117947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117948⟩, True.intro⟩, step117949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117950⟩, step117951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71218 : Forces 14 118 12 [1,7,0,4,0,10,0,9,6,11,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e622414834618830c2),(527,p 0x1b356a16b49324e61a31482c418820c2)] ?_
  decide +kernel

theorem step117952 : Forces 14 118 13 [1,7,0,4,0,10,0,9,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117953 : Forces 14 118 13 [1,7,12,4,0,10,0,9,6,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117954 : Forces 14 118 13 [1,7,0,4,12,10,0,9,6,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152598 : Forces 14 118 14 [1,7,0,4,0,10,12,9,6,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152599 : Forces 14 118 14 [1,7,13,4,0,10,12,9,6,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step152600 : Forces 14 118 14 [1,7,0,4,13,10,12,9,6,0,11,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step152601 : Forces 14 118 14 [1,7,0,4,0,10,12,9,6,13,11,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step117955 : Forces 14 118 13 [1,7,0,4,0,10,12,9,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step152598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152599⟩, True.intro⟩, step152600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117956 : Forces 14 118 13 [1,7,0,4,0,10,0,9,6,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step71219 : Forces 14 118 12 [1,7,0,4,0,10,0,9,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step117952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117953⟩, True.intro⟩, step117954⟩, True.intro⟩, step117955⟩, True.intro⟩, True.intro⟩, step117956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37788 : Forces 14 118 11 [1,7,0,4,0,10,0,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step71214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71215⟩, True.intro⟩, step71216⟩, True.intro⟩, step71217⟩, True.intro⟩, True.intro⟩, step71218⟩, step71219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71220 : Forces 14 118 12 [1,7,0,4,0,0,10,9,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step71221 : Forces 14 118 12 [1,7,11,4,0,0,10,9,6,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step71222 : Forces 14 118 12 [1,7,0,4,11,0,10,9,6,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step117957 : Forces 14 118 13 [1,7,0,4,0,11,10,9,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117958 : Forces 14 118 13 [1,7,12,4,0,11,10,9,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step117959 : Forces 14 118 13 [1,7,0,4,12,11,10,9,6,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step117960 : Forces 14 118 13 [1,7,0,4,0,11,10,9,6,12,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad22d6822394834518828c2),(257,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step117961 : Forces 14 118 13 [1,7,0,4,0,11,10,9,6,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step71223 : Forces 14 118 12 [1,7,0,4,0,11,10,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step117957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117958⟩, True.intro⟩, step117959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117960⟩, step117961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71224 : Forces 14 118 12 [1,7,0,4,0,0,10,9,6,11,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x1b356a1ab48d5a0aa2414834518828c2),(1,p 0x1b356a1ab48b5a0aa2414834518828c2),(2,p 0x6cd5a889a31482c418820c2)] ?_
  decide +kernel

theorem step117962 : Forces 14 118 13 [1,7,0,4,0,0,10,9,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117963 : Forces 14 118 13 [1,7,12,4,0,0,10,9,6,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117964 : Forces 14 118 13 [1,7,0,4,12,0,10,9,6,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152602 : Forces 14 118 14 [1,7,0,4,0,12,10,9,6,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152603 : Forces 14 118 14 [1,7,13,4,0,12,10,9,6,0,11,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step152604 : Forces 14 118 14 [1,7,0,4,13,12,10,9,6,0,11,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step152605 : Forces 14 118 14 [1,7,0,4,0,12,10,9,6,13,11,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step117965 : Forces 14 118 13 [1,7,0,4,0,12,10,9,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step152602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152603⟩, True.intro⟩, step152604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117966 : Forces 14 118 13 [1,7,0,4,0,0,10,9,6,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step71225 : Forces 14 118 12 [1,7,0,4,0,0,10,9,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step117962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117963⟩, True.intro⟩, step117964⟩, step117965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37789 : Forces 14 118 11 [1,7,0,4,0,0,10,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step71220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71221⟩, True.intro⟩, step71222⟩, step71223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71224⟩, step71225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37790 : Forces 14 118 11 [1,7,0,4,0,0,0,9,6,10,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad231682aaa2394834518828c2),(370,p 0x1b316a2689a31482c418820c2)] ?_
  decide +kernel

theorem step37791 : Forces 14 118 11 [1,7,0,4,0,0,0,9,6,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step20367 : Forces 14 118 10 [1,7,0,4,0,0,0,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step37785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37786⟩, True.intro⟩, step37787⟩, step37788⟩, step37789⟩, True.intro⟩, True.intro⟩, step37790⟩, step37791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20368 : Forces 14 118 10 [1,7,0,4,0,0,0,0,6,9,0,3,2] [] Required := by
  refine priced 10002 [(263,p 0xd9ab50d5a4daaaa2394834518828c2),(658,p 0xd9ab50d5a4aaa99e394834518828c2),(132,p 0xd9ab50b5a4aa689a314824418820c2),(526,p 0x89e318c)] ?_
  decide +kernel

theorem step37792 : Forces 14 118 11 [1,7,0,4,0,0,0,0,6,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step37793 : Forces 14 118 11 [1,7,10,4,0,0,0,0,6,0,9,3,2] [] Required := by
  refine collision 2 4 10 13 14 ?_
  decide +kernel

theorem step37794 : Forces 14 118 11 [1,7,0,4,10,0,0,0,6,0,9,3,2] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step71226 : Forces 14 118 12 [1,7,0,4,0,10,0,0,6,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step71227 : Forces 14 118 12 [1,7,11,4,0,10,0,0,6,0,9,3,2] [] Required := by
  refine priced 5 [(1,p 0x3252924d11ce61a2948),(1,p 0x52944cf1ce6162948)] ?_
  decide +kernel

theorem step71228 : Forces 14 118 12 [1,7,0,4,11,10,0,0,6,0,9,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b35492ea92730839439c834518828c2),(1,p 0x1b35492a992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step71229 : Forces 14 118 12 [1,7,0,4,0,10,11,0,6,0,9,3,2] [] Required := by
  refine priced 10000 [(741,p 0x1b35492a4a0e25061e394834518828c2),(370,p 0x1b35492a4a0e25061e39482c418820c2),(2222,p 0x4210)] ?_
  decide +kernel

theorem step152606 : Forces 14 118 14 [1,7,0,4,0,10,0,11,6,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step152607 : Forces 14 118 14 [1,7,13,4,0,10,0,11,6,0,9,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step152608 : Forces 14 118 14 [1,7,0,4,13,10,0,11,6,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step178600 : Forces 14 118 16 [1,7,0,4,0,10,13,11,6,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178601 : Forces 14 118 16 [1,7,15,4,0,10,13,11,6,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 23 ?_
  decide +kernel

theorem step183820 : Forces 14 118 17 [1,7,0,4,15,10,13,11,6,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183821 : Forces 14 118 17 [1,7,16,4,15,10,13,11,6,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 24 ?_
  decide +kernel

theorem step183822 : Forces 14 118 17 [1,7,0,4,15,10,13,11,6,16,9,3,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step178602 : Forces 14 118 16 [1,7,0,4,15,10,13,11,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step183820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178603 : Forces 14 118 16 [1,7,0,4,0,10,13,11,6,15,9,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step169625 : Forces 14 118 15 [1,7,0,4,0,10,13,11,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step178600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178601⟩, True.intro⟩, step178602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152609 : Forces 14 118 14 [1,7,0,4,0,10,13,11,6,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169625
  decide +kernel

theorem step152610 : Forces 14 118 14 [1,7,0,4,0,10,0,11,6,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step117967 : Forces 14 118 13 [1,7,0,4,0,10,0,11,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step152606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152607⟩, True.intro⟩, step152608⟩, True.intro⟩, step152609⟩, True.intro⟩, True.intro⟩, step152610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71230 : Forces 14 118 12 [1,7,0,4,0,10,0,11,6,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117967
  decide +kernel

theorem step71231 : Forces 14 118 12 [1,7,0,4,0,10,0,0,6,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step37795 : Forces 14 118 11 [1,7,0,4,0,10,0,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step71226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71227⟩, True.intro⟩, step71228⟩, True.intro⟩, step71229⟩, step71230⟩, True.intro⟩, step71231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71232 : Forces 14 118 12 [1,7,0,4,0,0,10,0,6,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step71233 : Forces 14 118 12 [1,7,11,4,0,0,10,0,6,0,9,3,2] [] Required := by
  refine priced 10000 [(213,p 0x1b35492a4a0e4cf1ca40c51852882942),(638,p 0x6cd524a9283913462902946),(2340,p 0x14a5094207962948)] ?_
  decide +kernel

theorem step71234 : Forces 14 118 12 [1,7,0,4,11,0,10,0,6,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c731439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step71235 : Forces 14 118 12 [1,7,0,4,0,11,10,0,6,0,9,3,2] [] Required := by
  refine priced 10000 [(741,p 0x1b35492a4a0e25061e394834518828c2),(370,p 0x1b35492a4a0e25061e39482c418820c2),(2222,p 0x4210)] ?_
  decide +kernel

theorem step152611 : Forces 14 118 14 [1,7,0,4,0,0,10,11,6,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step152612 : Forces 14 118 14 [1,7,13,4,0,0,10,11,6,0,9,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step152613 : Forces 14 118 14 [1,7,0,4,13,0,10,11,6,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step178604 : Forces 14 118 16 [1,7,0,4,0,13,10,11,6,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178605 : Forces 14 118 16 [1,7,15,4,0,13,10,11,6,0,9,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step183823 : Forces 14 118 17 [1,7,0,4,15,13,10,11,6,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183824 : Forces 14 118 17 [1,7,16,4,15,13,10,11,6,0,9,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step183825 : Forces 14 118 17 [1,7,0,4,15,13,10,11,6,16,9,3,2] [] Required := by
  refine collision 4 6 9 12 28 ?_
  decide +kernel

theorem step178606 : Forces 14 118 16 [1,7,0,4,15,13,10,11,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step183823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178607 : Forces 14 118 16 [1,7,0,4,0,13,10,11,6,15,9,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step169626 : Forces 14 118 15 [1,7,0,4,0,13,10,11,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step178604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178605⟩, True.intro⟩, step178606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152614 : Forces 14 118 14 [1,7,0,4,0,13,10,11,6,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169626
  decide +kernel

theorem step152615 : Forces 14 118 14 [1,7,0,4,0,0,10,11,6,13,9,3,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step117968 : Forces 14 118 13 [1,7,0,4,0,0,10,11,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step152611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152612⟩, True.intro⟩, step152613⟩, step152614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71236 : Forces 14 118 12 [1,7,0,4,0,0,10,11,6,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117968
  decide +kernel

theorem step71237 : Forces 14 118 12 [1,7,0,4,0,0,10,0,6,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37796 : Forces 14 118 11 [1,7,0,4,0,0,10,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step71232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71233⟩, True.intro⟩, step71234⟩, step71235⟩, True.intro⟩, step71236⟩, True.intro⟩, step71237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71238 : Forces 14 118 12 [1,7,0,4,0,0,0,10,6,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step71239 : Forces 14 118 12 [1,7,11,4,0,0,0,10,6,0,9,3,2] [] Required := by
  refine priced 10001 [(1429,p 0x1729492279a2948),(1428,p 0x172949226962948),(1429,p 0xa52889a294a)] ?_
  decide +kernel

theorem step71240 : Forces 14 118 12 [1,7,0,4,11,0,0,10,6,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b354914a41344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step152616 : Forces 14 118 14 [1,7,0,4,0,11,0,10,6,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step152617 : Forces 14 118 14 [1,7,13,4,0,11,0,10,6,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x365a9229482641cc3462902946),(2,p 0x16a5111ce61a2948)] ?_
  decide +kernel

theorem step152618 : Forces 14 118 14 [1,7,0,4,13,11,0,10,6,0,9,3,2] [] Required := by
  refine priced 10003 [(526,p 0xd9aa48b520992730739439c834518828c2),(527,p 0xd9aa48a520992730739439c82c518828c2),(1579,p 0x39ce)] ?_
  decide +kernel

theorem step178608 : Forces 14 118 16 [1,7,0,4,0,11,13,10,6,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178609 : Forces 14 118 16 [1,7,15,4,0,11,13,10,6,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step185859 : Forces 14 118 18 [1,7,0,4,15,11,13,10,6,0,9,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185860 : Forces 14 118 18 [1,7,17,4,15,11,13,10,6,0,9,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step185861 : Forces 14 118 18 [1,7,0,4,15,11,13,10,6,17,9,3,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step183826 : Forces 14 118 17 [1,7,0,4,15,11,13,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step185859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178610 : Forces 14 118 16 [1,7,0,4,15,11,13,10,6,0,9,3,2] [] Required := by
  refine advance 7 9 ?_ step183826
  decide +kernel

theorem step178611 : Forces 14 118 16 [1,7,0,4,0,11,13,10,6,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169627 : Forces 14 118 15 [1,7,0,4,0,11,13,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step178608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178609⟩, True.intro⟩, step178610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152619 : Forces 14 118 14 [1,7,0,4,0,11,13,10,6,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169627
  decide +kernel

theorem step152620 : Forces 14 118 14 [1,7,0,4,0,11,0,10,6,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step117969 : Forces 14 118 13 [1,7,0,4,0,11,0,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step152616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152617⟩, True.intro⟩, step152618⟩, True.intro⟩, step152619⟩, True.intro⟩, True.intro⟩, step152620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71241 : Forces 14 118 12 [1,7,0,4,0,11,0,10,6,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117969
  decide +kernel

theorem step152621 : Forces 14 118 14 [1,7,0,4,0,0,11,10,6,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step152622 : Forces 14 118 14 [1,7,13,4,0,0,11,10,6,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step152623 : Forces 14 118 14 [1,7,0,4,13,0,11,10,6,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step178612 : Forces 14 118 16 [1,7,0,4,0,13,11,10,6,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178613 : Forces 14 118 16 [1,7,15,4,0,13,11,10,6,0,9,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step185862 : Forces 14 118 18 [1,7,0,4,15,13,11,10,6,0,9,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185863 : Forces 14 118 18 [1,7,17,4,15,13,11,10,6,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step185864 : Forces 14 118 18 [1,7,0,4,15,13,11,10,6,17,9,3,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step183827 : Forces 14 118 17 [1,7,0,4,15,13,11,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step185862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178614 : Forces 14 118 16 [1,7,0,4,15,13,11,10,6,0,9,3,2] [] Required := by
  refine advance 7 9 ?_ step183827
  decide +kernel

theorem step178615 : Forces 14 118 16 [1,7,0,4,0,13,11,10,6,15,9,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step169628 : Forces 14 118 15 [1,7,0,4,0,13,11,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step178612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178613⟩, True.intro⟩, step178614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152624 : Forces 14 118 14 [1,7,0,4,0,13,11,10,6,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169628
  decide +kernel

theorem step152625 : Forces 14 118 14 [1,7,0,4,0,0,11,10,6,13,9,3,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step117970 : Forces 14 118 13 [1,7,0,4,0,0,11,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step152621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152622⟩, True.intro⟩, step152623⟩, step152624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71242 : Forces 14 118 12 [1,7,0,4,0,0,11,10,6,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117970
  decide +kernel

theorem step71243 : Forces 14 118 12 [1,7,0,4,0,0,0,10,6,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step37797 : Forces 14 118 11 [1,7,0,4,0,0,0,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step71238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71239⟩, True.intro⟩, step71240⟩, step71241⟩, step71242⟩, True.intro⟩, True.intro⟩, step71243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37798 : Forces 14 118 11 [1,7,0,4,0,0,0,0,6,10,9,3,2] [] Required := by
  refine priced 58 [(4,p 0xbaa9a2394834518828c2),(2,p 0xaa689e314824418820c2),(2,p 0x2689e314a1c318818c2)] ?_
  decide +kernel

theorem step20369 : Forces 14 118 10 [1,7,0,4,0,0,0,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step37792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37793⟩, True.intro⟩, step37794⟩, step37795⟩, step37796⟩, step37797⟩, True.intro⟩, step37798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4629 : Forces 14 118 8 [1,0,7,4,0,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(592,p 0x1b6cd524baa9a2394818a3162882),(66,p 0x1b6cd524aa699e394818a3162882),(131,p 0x1b6cd524aa699e314814a3122082),(66,p 0x1b6cc524aa699e314814a3122082),(263,p 0x1b54a5249a679a314814a3122082),(264,p 0x36a94a4934cf14a5122082),(65,p 0x36a94a4933cd14a5122082)] ?_
  decide +kernel

theorem step4630 : Forces 14 118 8 [1,0,0,4,7,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(11,p 0x1b6cd524daa992628931079a3082),(723,p 0x1b6cd524baa99062873106962882),(234,p 0x1b6cc524aa699062873105962882),(33,p 0x6ca5289a678c62863105922082),(67,p 0xd5ac9a268c628631048a1082),(89,p 0x1ab59344631838a1082),(67,p 0x1ab5933c631838a1082)] ?_
  decide +kernel

end Pure14L118
