import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step121556 : Forces 13 101 11 [1,6,0,8,0,0,0,4,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step193903 : Forces 13 101 12 [1,6,10,8,0,0,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step282562 : Forces 13 101 13 [1,6,10,8,11,0,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step412215 : Forces 13 101 15 [1,6,10,8,11,12,0,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412216 : Forces 13 101 15 [1,6,10,8,11,12,14,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step412217 : Forces 13 101 15 [1,6,10,8,11,12,0,4,9,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step365224 : Forces 13 101 14 [1,6,10,8,11,12,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412216⟩, True.intro⟩, True.intro⟩, step412217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282563 : Forces 13 101 13 [1,6,10,8,11,12,0,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365224
  decide +kernel

theorem step282564 : Forces 13 101 13 [1,6,10,8,11,0,12,4,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step282565 : Forces 13 101 13 [1,6,10,8,11,0,0,4,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193904 : Forces 13 101 12 [1,6,10,8,11,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282563⟩, step282564⟩, True.intro⟩, True.intro⟩, step282565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282566 : Forces 13 101 13 [1,6,10,8,0,11,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step412218 : Forces 13 101 15 [1,6,10,8,12,11,0,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412219 : Forces 13 101 15 [1,6,10,8,12,11,14,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step412220 : Forces 13 101 15 [1,6,10,8,12,11,0,4,9,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step365225 : Forces 13 101 14 [1,6,10,8,12,11,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412219⟩, True.intro⟩, True.intro⟩, step412220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282567 : Forces 13 101 13 [1,6,10,8,12,11,0,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365225
  decide +kernel

theorem step282568 : Forces 13 101 13 [1,6,10,8,0,11,12,4,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step282569 : Forces 13 101 13 [1,6,10,8,0,11,0,4,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193905 : Forces 13 101 12 [1,6,10,8,0,11,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282567⟩, True.intro⟩, step282568⟩, True.intro⟩, True.intro⟩, step282569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193906 : Forces 13 101 12 [1,6,10,8,0,0,11,4,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step193907 : Forces 13 101 12 [1,6,10,8,0,0,0,4,9,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121557 : Forces 13 101 11 [1,6,10,8,0,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step193903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193904⟩, step193905⟩, step193906⟩, True.intro⟩, True.intro⟩, step193907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193908 : Forces 13 101 12 [1,6,0,8,10,0,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step193909 : Forces 13 101 12 [1,6,11,8,10,0,0,4,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step282570 : Forces 13 101 13 [1,6,0,8,10,11,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282571 : Forces 13 101 13 [1,6,12,8,10,11,0,4,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step412221 : Forces 13 101 15 [1,6,0,8,10,11,12,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412222 : Forces 13 101 15 [1,6,14,8,10,11,12,4,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step412223 : Forces 13 101 15 [1,6,0,8,10,11,12,4,9,14,2,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step365226 : Forces 13 101 14 [1,6,0,8,10,11,12,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282572 : Forces 13 101 13 [1,6,0,8,10,11,12,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365226
  decide +kernel

theorem step282573 : Forces 13 101 13 [1,6,0,8,10,11,0,4,9,12,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step193910 : Forces 13 101 12 [1,6,0,8,10,11,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282572⟩, True.intro⟩, True.intro⟩, step282573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282574 : Forces 13 101 13 [1,6,0,8,10,0,11,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step282575 : Forces 13 101 13 [1,6,12,8,10,0,11,4,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step412224 : Forces 13 101 15 [1,6,0,8,10,12,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412225 : Forces 13 101 15 [1,6,14,8,10,12,11,4,9,0,2,3] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step412226 : Forces 13 101 15 [1,6,0,8,10,12,11,4,9,14,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step365227 : Forces 13 101 14 [1,6,0,8,10,12,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282576 : Forces 13 101 13 [1,6,0,8,10,12,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365227
  decide +kernel

theorem step282577 : Forces 13 101 13 [1,6,0,8,10,0,11,4,9,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step193911 : Forces 13 101 12 [1,6,0,8,10,0,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282575⟩, True.intro⟩, True.intro⟩, step282576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193912 : Forces 13 101 12 [1,6,0,8,10,0,0,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121558 : Forces 13 101 11 [1,6,0,8,10,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step193908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193909⟩, True.intro⟩, True.intro⟩, step193910⟩, step193911⟩, True.intro⟩, True.intro⟩, step193912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193913 : Forces 13 101 12 [1,6,0,8,0,10,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step282578 : Forces 13 101 13 [1,6,11,8,0,10,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step412227 : Forces 13 101 15 [1,6,11,8,12,10,0,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412228 : Forces 13 101 15 [1,6,11,8,12,10,14,4,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step412229 : Forces 13 101 15 [1,6,11,8,12,10,0,4,9,14,2,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step365228 : Forces 13 101 14 [1,6,11,8,12,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412228⟩, True.intro⟩, True.intro⟩, step412229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282579 : Forces 13 101 13 [1,6,11,8,12,10,0,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365228
  decide +kernel

theorem step282580 : Forces 13 101 13 [1,6,11,8,0,10,12,4,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step282581 : Forces 13 101 13 [1,6,11,8,0,10,0,4,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193914 : Forces 13 101 12 [1,6,11,8,0,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282579⟩, True.intro⟩, step282580⟩, True.intro⟩, True.intro⟩, step282581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282582 : Forces 13 101 13 [1,6,0,8,11,10,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282583 : Forces 13 101 13 [1,6,12,8,11,10,0,4,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step412230 : Forces 13 101 15 [1,6,0,8,11,10,12,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412231 : Forces 13 101 15 [1,6,14,8,11,10,12,4,9,0,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step412232 : Forces 13 101 15 [1,6,0,8,11,10,12,4,9,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step365229 : Forces 13 101 14 [1,6,0,8,11,10,12,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282584 : Forces 13 101 13 [1,6,0,8,11,10,12,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365229
  decide +kernel

theorem step282585 : Forces 13 101 13 [1,6,0,8,11,10,0,4,9,12,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step193915 : Forces 13 101 12 [1,6,0,8,11,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282584⟩, True.intro⟩, True.intro⟩, step282585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282586 : Forces 13 101 13 [1,6,0,8,0,10,11,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step412233 : Forces 13 101 15 [1,6,12,8,0,10,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412234 : Forces 13 101 15 [1,6,12,8,14,10,11,4,9,0,2,3] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step412235 : Forces 13 101 15 [1,6,12,8,0,10,11,4,9,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step365230 : Forces 13 101 14 [1,6,12,8,0,10,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282587 : Forces 13 101 13 [1,6,12,8,0,10,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365230
  decide +kernel

theorem step412236 : Forces 13 101 15 [1,6,0,8,12,10,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412237 : Forces 13 101 15 [1,6,14,8,12,10,11,4,9,0,2,3] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step412238 : Forces 13 101 15 [1,6,0,8,12,10,11,4,9,14,2,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step365231 : Forces 13 101 14 [1,6,0,8,12,10,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282588 : Forces 13 101 13 [1,6,0,8,12,10,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365231
  decide +kernel

theorem step282589 : Forces 13 101 13 [1,6,0,8,0,10,11,4,9,12,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step193916 : Forces 13 101 12 [1,6,0,8,0,10,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282587⟩, True.intro⟩, step282588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193917 : Forces 13 101 12 [1,6,0,8,0,10,0,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121559 : Forces 13 101 11 [1,6,0,8,0,10,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step193913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193914⟩, True.intro⟩, step193915⟩, True.intro⟩, step193916⟩, True.intro⟩, True.intro⟩, step193917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193918 : Forces 13 101 12 [1,6,0,8,0,0,10,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step282590 : Forces 13 101 13 [1,6,11,8,0,0,10,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step435831 : Forces 13 101 16 [1,6,11,8,12,0,10,4,9,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step435832 : Forces 13 101 16 [1,6,11,8,12,15,10,4,9,0,2,3] [] Required := by
  refine collision 0 5 5 9 38 ?_
  decide +kernel

theorem step435833 : Forces 13 101 16 [1,6,11,8,12,0,10,4,9,15,2,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step412239 : Forces 13 101 15 [1,6,11,8,12,0,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step435831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365232 : Forces 13 101 14 [1,6,11,8,12,0,10,4,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step412239
  decide +kernel

theorem step282591 : Forces 13 101 13 [1,6,11,8,12,0,10,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365232
  decide +kernel

theorem step282592 : Forces 13 101 13 [1,6,11,8,0,12,10,4,9,0,2,3] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step282593 : Forces 13 101 13 [1,6,11,8,0,0,10,4,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193919 : Forces 13 101 12 [1,6,11,8,0,0,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282591⟩, step282592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282594 : Forces 13 101 13 [1,6,0,8,11,0,10,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step282595 : Forces 13 101 13 [1,6,12,8,11,0,10,4,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step282596 : Forces 13 101 13 [1,6,0,8,11,12,10,4,9,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step282597 : Forces 13 101 13 [1,6,0,8,11,0,10,4,9,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193920 : Forces 13 101 12 [1,6,0,8,11,0,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282595⟩, True.intro⟩, True.intro⟩, step282596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282598 : Forces 13 101 13 [1,6,0,8,0,11,10,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step435834 : Forces 13 101 16 [1,6,12,8,0,11,10,4,9,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step435835 : Forces 13 101 16 [1,6,12,8,15,11,10,4,9,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step435836 : Forces 13 101 16 [1,6,12,8,0,11,10,4,9,15,2,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step412240 : Forces 13 101 15 [1,6,12,8,0,11,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step435834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365233 : Forces 13 101 14 [1,6,12,8,0,11,10,4,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step412240
  decide +kernel

theorem step282599 : Forces 13 101 13 [1,6,12,8,0,11,10,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365233
  decide +kernel

theorem step282600 : Forces 13 101 13 [1,6,0,8,12,11,10,4,9,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step282601 : Forces 13 101 13 [1,6,0,8,0,11,10,4,9,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193921 : Forces 13 101 12 [1,6,0,8,0,11,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282599⟩, True.intro⟩, step282600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193922 : Forces 13 101 12 [1,6,0,8,0,0,10,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121560 : Forces 13 101 11 [1,6,0,8,0,0,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step193918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193919⟩, True.intro⟩, step193920⟩, step193921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121561 : Forces 13 101 11 [1,6,0,8,0,0,0,4,9,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step66361 : Forces 13 101 10 [1,6,0,8,0,0,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step121556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121557⟩, True.intro⟩, step121558⟩, step121559⟩, step121560⟩, True.intro⟩, True.intro⟩, step121561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121562 : Forces 13 101 11 [1,6,0,8,0,0,0,4,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step121563 : Forces 13 101 11 [1,6,10,8,0,0,0,4,0,9,2,3] [] Required := by
  refine priced 33 [(1,p 0x1931282689a2948),(2,p 0x1725282279a2948),(6,p 0x1325282279a2948),(2,p 0x1325282269a2948)] ?_
  decide +kernel

theorem step282602 : Forces 13 101 13 [1,6,0,8,10,0,0,4,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step282603 : Forces 13 101 13 [1,6,12,8,10,0,0,4,0,9,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step365234 : Forces 13 101 14 [1,6,0,8,10,12,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step435837 : Forces 13 101 16 [1,6,13,8,10,12,0,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435838 : Forces 13 101 16 [1,6,13,8,10,12,15,4,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step435839 : Forces 13 101 16 [1,6,13,8,10,12,0,4,15,9,2,3] [] Required := by
  refine collision 3 6 7 11 30 ?_
  decide +kernel

theorem step412241 : Forces 13 101 15 [1,6,13,8,10,12,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435838⟩, True.intro⟩, step435839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365235 : Forces 13 101 14 [1,6,13,8,10,12,0,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412241
  decide +kernel

theorem step435840 : Forces 13 101 16 [1,6,0,8,10,12,13,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435841 : Forces 13 101 16 [1,6,15,8,10,12,13,4,0,9,2,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step435842 : Forces 13 101 16 [1,6,0,8,10,12,13,4,15,9,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step412242 : Forces 13 101 15 [1,6,0,8,10,12,13,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365236 : Forces 13 101 14 [1,6,0,8,10,12,13,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412242
  decide +kernel

theorem step365237 : Forces 13 101 14 [1,6,0,8,10,12,0,4,13,9,2,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step282604 : Forces 13 101 13 [1,6,0,8,10,12,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365236⟩, True.intro⟩, step365237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365238 : Forces 13 101 14 [1,6,0,8,10,0,12,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step365239 : Forces 13 101 14 [1,6,13,8,10,0,12,4,0,9,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a0318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step435843 : Forces 13 101 16 [1,6,0,8,10,13,12,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435844 : Forces 13 101 16 [1,6,15,8,10,13,12,4,0,9,2,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step435845 : Forces 13 101 16 [1,6,0,8,10,13,12,4,15,9,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step412243 : Forces 13 101 15 [1,6,0,8,10,13,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365240 : Forces 13 101 14 [1,6,0,8,10,13,12,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412243
  decide +kernel

theorem step365241 : Forces 13 101 14 [1,6,0,8,10,0,12,4,13,9,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] ?_
  decide +kernel

theorem step282605 : Forces 13 101 13 [1,6,0,8,10,0,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365239⟩, True.intro⟩, True.intro⟩, step365240⟩, True.intro⟩, True.intro⟩, step365241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282606 : Forces 13 101 13 [1,6,0,8,10,0,0,4,12,9,2,3] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step193923 : Forces 13 101 12 [1,6,0,8,10,0,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step282602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282603⟩, True.intro⟩, True.intro⟩, step282604⟩, step282605⟩, True.intro⟩, step282606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121564 : Forces 13 101 11 [1,6,0,8,10,0,0,4,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step193923
  decide +kernel

theorem step282607 : Forces 13 101 13 [1,6,0,8,0,10,0,4,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step365242 : Forces 13 101 14 [1,6,12,8,0,10,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step435846 : Forces 13 101 16 [1,6,12,8,13,10,0,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435847 : Forces 13 101 16 [1,6,12,8,13,10,15,4,0,9,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step435848 : Forces 13 101 16 [1,6,12,8,13,10,0,4,15,9,2,3] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step412244 : Forces 13 101 15 [1,6,12,8,13,10,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435847⟩, True.intro⟩, step435848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365243 : Forces 13 101 14 [1,6,12,8,13,10,0,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412244
  decide +kernel

theorem step365244 : Forces 13 101 14 [1,6,12,8,0,10,13,4,0,9,2,3] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step365245 : Forces 13 101 14 [1,6,12,8,0,10,0,4,13,9,2,3] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step282608 : Forces 13 101 13 [1,6,12,8,0,10,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365243⟩, True.intro⟩, step365244⟩, True.intro⟩, step365245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365246 : Forces 13 101 14 [1,6,0,8,12,10,0,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step365247 : Forces 13 101 14 [1,6,13,8,12,10,0,4,0,9,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step435849 : Forces 13 101 16 [1,6,0,8,12,10,13,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435850 : Forces 13 101 16 [1,6,15,8,12,10,13,4,0,9,2,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step435851 : Forces 13 101 16 [1,6,0,8,12,10,13,4,15,9,2,3] [] Required := by
  refine collision 3 6 7 11 30 ?_
  decide +kernel

theorem step412245 : Forces 13 101 15 [1,6,0,8,12,10,13,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365248 : Forces 13 101 14 [1,6,0,8,12,10,13,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412245
  decide +kernel

theorem step365249 : Forces 13 101 14 [1,6,0,8,12,10,0,4,13,9,2,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step282609 : Forces 13 101 13 [1,6,0,8,12,10,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365248⟩, True.intro⟩, step365249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365250 : Forces 13 101 14 [1,6,0,8,0,10,12,4,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step435852 : Forces 13 101 16 [1,6,13,8,0,10,12,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step449570 : Forces 13 101 18 [1,6,13,8,15,10,12,4,0,9,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449571 : Forces 13 101 18 [1,6,13,8,15,10,12,4,17,9,2,3] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step445768 : Forces 13 101 17 [1,6,13,8,15,10,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step449570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435853 : Forces 13 101 16 [1,6,13,8,15,10,12,4,0,9,2,3] [] Required := by
  refine advance 6 8 ?_ step445768
  decide +kernel

theorem step435854 : Forces 13 101 16 [1,6,13,8,0,10,12,4,15,9,2,3] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step412246 : Forces 13 101 15 [1,6,13,8,0,10,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365251 : Forces 13 101 14 [1,6,13,8,0,10,12,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412246
  decide +kernel

theorem step435855 : Forces 13 101 16 [1,6,0,8,13,10,12,4,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435856 : Forces 13 101 16 [1,6,15,8,13,10,12,4,0,9,2,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step435857 : Forces 13 101 16 [1,6,0,8,13,10,12,4,15,9,2,3] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step412247 : Forces 13 101 15 [1,6,0,8,13,10,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step435855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365252 : Forces 13 101 14 [1,6,0,8,13,10,12,4,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step412247
  decide +kernel

theorem step365253 : Forces 13 101 14 [1,6,0,8,0,10,12,4,13,9,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step282610 : Forces 13 101 13 [1,6,0,8,0,10,12,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step365250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365251⟩, True.intro⟩, step365252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282611 : Forces 13 101 13 [1,6,0,8,0,10,0,4,12,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step193924 : Forces 13 101 12 [1,6,0,8,0,10,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step282607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282608⟩, True.intro⟩, step282609⟩, True.intro⟩, step282610⟩, True.intro⟩, step282611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121565 : Forces 13 101 11 [1,6,0,8,0,10,0,4,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step193924
  decide +kernel

theorem step121566 : Forces 13 101 11 [1,6,0,8,0,0,10,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step121567 : Forces 13 101 11 [1,6,0,8,0,0,0,4,10,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step66362 : Forces 13 101 10 [1,6,0,8,0,0,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step121562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121563⟩, True.intro⟩, step121564⟩, step121565⟩, step121566⟩, True.intro⟩, step121567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66363 : Forces 13 101 10 [1,6,0,0,8,0,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step121568 : Forces 13 101 11 [1,6,9,0,8,0,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step193925 : Forces 13 101 12 [1,6,9,10,8,0,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step193926 : Forces 13 101 12 [1,6,9,10,8,11,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step193927 : Forces 13 101 12 [1,6,9,10,8,0,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step193928 : Forces 13 101 12 [1,6,9,10,8,0,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step193929 : Forces 13 101 12 [1,6,9,10,8,0,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121569 : Forces 13 101 11 [1,6,9,10,8,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193926⟩, step193927⟩, True.intro⟩, step193928⟩, step193929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193930 : Forces 13 101 12 [1,6,9,0,8,10,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step282612 : Forces 13 101 13 [1,6,9,11,8,10,0,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step282613 : Forces 13 101 13 [1,6,9,11,8,10,12,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step282614 : Forces 13 101 13 [1,6,9,11,8,10,0,4,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step282615 : Forces 13 101 13 [1,6,9,11,8,10,0,4,0,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a041ce)] ?_
  decide +kernel

theorem step193931 : Forces 13 101 12 [1,6,9,11,8,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282613⟩, True.intro⟩, step282614⟩, step282615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193932 : Forces 13 101 12 [1,6,9,0,8,10,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step193933 : Forces 13 101 12 [1,6,9,0,8,10,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step193934 : Forces 13 101 12 [1,6,9,0,8,10,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121570 : Forces 13 101 11 [1,6,9,0,8,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193931⟩, True.intro⟩, True.intro⟩, step193932⟩, True.intro⟩, step193933⟩, step193934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193935 : Forces 13 101 12 [1,6,9,0,8,0,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step282616 : Forces 13 101 13 [1,6,9,11,8,0,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step282617 : Forces 13 101 13 [1,6,9,11,8,12,10,4,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step282618 : Forces 13 101 13 [1,6,9,11,8,0,10,4,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step282619 : Forces 13 101 13 [1,6,9,11,8,0,10,4,0,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193936 : Forces 13 101 12 [1,6,9,11,8,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282617⟩, True.intro⟩, True.intro⟩, step282618⟩, step282619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282620 : Forces 13 101 13 [1,6,9,0,8,11,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step282621 : Forces 13 101 13 [1,6,9,12,8,11,10,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step282622 : Forces 13 101 13 [1,6,9,0,8,11,10,4,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step282623 : Forces 13 101 13 [1,6,9,0,8,11,10,4,0,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193937 : Forces 13 101 12 [1,6,9,0,8,11,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282622⟩, step282623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193938 : Forces 13 101 12 [1,6,9,0,8,0,10,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step193939 : Forces 13 101 12 [1,6,9,0,8,0,10,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121571 : Forces 13 101 11 [1,6,9,0,8,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193936⟩, True.intro⟩, step193937⟩, True.intro⟩, True.intro⟩, step193938⟩, step193939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193940 : Forces 13 101 12 [1,6,9,0,8,0,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step282624 : Forces 13 101 13 [1,6,9,11,8,0,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step282625 : Forces 13 101 13 [1,6,9,11,8,12,0,4,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step282626 : Forces 13 101 13 [1,6,9,11,8,0,12,4,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step282627 : Forces 13 101 13 [1,6,9,11,8,0,0,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step193941 : Forces 13 101 12 [1,6,9,11,8,0,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282625⟩, step282626⟩, True.intro⟩, True.intro⟩, step282627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282628 : Forces 13 101 13 [1,6,9,0,8,11,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step365254 : Forces 13 101 14 [1,6,9,12,8,11,0,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step365255 : Forces 13 101 14 [1,6,9,12,8,11,13,4,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step365256 : Forces 13 101 14 [1,6,9,12,8,11,0,4,10,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step282629 : Forces 13 101 13 [1,6,9,12,8,11,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365255⟩, True.intro⟩, True.intro⟩, step365256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282630 : Forces 13 101 13 [1,6,9,0,8,11,12,4,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step282631 : Forces 13 101 13 [1,6,9,0,8,11,0,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step193942 : Forces 13 101 12 [1,6,9,0,8,11,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282629⟩, True.intro⟩, True.intro⟩, step282630⟩, True.intro⟩, True.intro⟩, step282631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193943 : Forces 13 101 12 [1,6,9,0,8,0,11,4,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step193944 : Forces 13 101 12 [1,6,9,0,8,0,0,4,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121572 : Forces 13 101 11 [1,6,9,0,8,0,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step193940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193941⟩, True.intro⟩, step193942⟩, step193943⟩, True.intro⟩, True.intro⟩, step193944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121573 : Forces 13 101 11 [1,6,9,0,8,0,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66364 : Forces 13 101 10 [1,6,9,0,8,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121569⟩, True.intro⟩, step121570⟩, step121571⟩, True.intro⟩, step121572⟩, step121573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121574 : Forces 13 101 11 [1,6,0,9,8,0,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step121575 : Forces 13 101 11 [1,6,10,9,8,0,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step193945 : Forces 13 101 12 [1,6,0,9,8,10,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step193946 : Forces 13 101 12 [1,6,11,9,8,10,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step282632 : Forces 13 101 13 [1,6,0,9,8,10,11,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step282633 : Forces 13 101 13 [1,6,12,9,8,10,11,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step282634 : Forces 13 101 13 [1,6,0,9,8,10,11,4,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step282635 : Forces 13 101 13 [1,6,0,9,8,10,11,4,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193947 : Forces 13 101 12 [1,6,0,9,8,10,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282634⟩, step282635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282636 : Forces 13 101 13 [1,6,0,9,8,10,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282637 : Forces 13 101 13 [1,6,12,9,8,10,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step282638 : Forces 13 101 13 [1,6,0,9,8,10,12,4,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step282639 : Forces 13 101 13 [1,6,0,9,8,10,0,4,11,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193948 : Forces 13 101 12 [1,6,0,9,8,10,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282638⟩, True.intro⟩, True.intro⟩, step282639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282640 : Forces 13 101 13 [1,6,0,9,8,10,0,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step282641 : Forces 13 101 13 [1,6,12,9,8,10,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step282642 : Forces 13 101 13 [1,6,0,9,8,10,12,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step282643 : Forces 13 101 13 [1,6,0,9,8,10,0,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step193949 : Forces 13 101 12 [1,6,0,9,8,10,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step282640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282642⟩, True.intro⟩, step282643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121576 : Forces 13 101 11 [1,6,0,9,8,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193947⟩, True.intro⟩, step193948⟩, step193949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193950 : Forces 13 101 12 [1,6,0,9,8,0,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step193951 : Forces 13 101 12 [1,6,11,9,8,0,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step282644 : Forces 13 101 13 [1,6,0,9,8,11,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step282645 : Forces 13 101 13 [1,6,12,9,8,11,10,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step365257 : Forces 13 101 14 [1,6,0,9,8,11,10,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365258 : Forces 13 101 14 [1,6,13,9,8,11,10,4,12,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step365259 : Forces 13 101 14 [1,6,0,9,8,11,10,4,12,13,2,3] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step282646 : Forces 13 101 13 [1,6,0,9,8,11,10,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step365257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282647 : Forces 13 101 13 [1,6,0,9,8,11,10,4,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193952 : Forces 13 101 12 [1,6,0,9,8,11,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282646⟩, step282647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282648 : Forces 13 101 13 [1,6,0,9,8,0,10,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step365260 : Forces 13 101 14 [1,6,12,9,8,0,10,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step365261 : Forces 13 101 14 [1,6,12,9,8,13,10,4,11,0,2,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step365262 : Forces 13 101 14 [1,6,12,9,8,0,10,4,11,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step282649 : Forces 13 101 13 [1,6,12,9,8,0,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365263 : Forces 13 101 14 [1,6,0,9,8,12,10,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365264 : Forces 13 101 14 [1,6,13,9,8,12,10,4,11,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step365265 : Forces 13 101 14 [1,6,0,9,8,12,10,4,11,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step282650 : Forces 13 101 13 [1,6,0,9,8,12,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282651 : Forces 13 101 13 [1,6,0,9,8,0,10,4,11,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193953 : Forces 13 101 12 [1,6,0,9,8,0,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282649⟩, True.intro⟩, True.intro⟩, step282650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282652 : Forces 13 101 13 [1,6,0,9,8,0,10,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step282653 : Forces 13 101 13 [1,6,12,9,8,0,10,4,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step435858 : Forces 13 101 16 [1,6,0,9,8,12,10,4,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435859 : Forces 13 101 16 [1,6,15,9,8,12,10,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step435860 : Forces 13 101 16 [1,6,0,9,8,12,10,4,15,11,2,3] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step412248 : Forces 13 101 15 [1,6,0,9,8,12,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step435858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365266 : Forces 13 101 14 [1,6,0,9,8,12,10,4,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step412248
  decide +kernel

theorem step282654 : Forces 13 101 13 [1,6,0,9,8,12,10,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365266
  decide +kernel

theorem step282655 : Forces 13 101 13 [1,6,0,9,8,0,10,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step193954 : Forces 13 101 12 [1,6,0,9,8,0,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step282652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282653⟩, True.intro⟩, True.intro⟩, step282654⟩, True.intro⟩, True.intro⟩, step282655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121577 : Forces 13 101 11 [1,6,0,9,8,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193951⟩, True.intro⟩, True.intro⟩, step193952⟩, True.intro⟩, True.intro⟩, step193953⟩, step193954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193955 : Forces 13 101 12 [1,6,0,9,8,0,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step193956 : Forces 13 101 12 [1,6,11,9,8,0,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step282656 : Forces 13 101 13 [1,6,0,9,8,11,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282657 : Forces 13 101 13 [1,6,12,9,8,11,0,4,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step365267 : Forces 13 101 14 [1,6,0,9,8,11,12,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365268 : Forces 13 101 14 [1,6,13,9,8,11,12,4,10,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step365269 : Forces 13 101 14 [1,6,0,9,8,11,12,4,10,13,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step282658 : Forces 13 101 13 [1,6,0,9,8,11,12,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282659 : Forces 13 101 13 [1,6,0,9,8,11,0,4,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193957 : Forces 13 101 12 [1,6,0,9,8,11,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282658⟩, True.intro⟩, True.intro⟩, step282659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282660 : Forces 13 101 13 [1,6,0,9,8,0,11,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step365270 : Forces 13 101 14 [1,6,12,9,8,0,11,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step365271 : Forces 13 101 14 [1,6,12,9,8,13,11,4,10,0,2,3] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step365272 : Forces 13 101 14 [1,6,12,9,8,0,11,4,10,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step282661 : Forces 13 101 13 [1,6,12,9,8,0,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365273 : Forces 13 101 14 [1,6,0,9,8,12,11,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365274 : Forces 13 101 14 [1,6,13,9,8,12,11,4,10,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step365275 : Forces 13 101 14 [1,6,0,9,8,12,11,4,10,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step282662 : Forces 13 101 13 [1,6,0,9,8,12,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282663 : Forces 13 101 13 [1,6,0,9,8,0,11,4,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193958 : Forces 13 101 12 [1,6,0,9,8,0,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282661⟩, True.intro⟩, True.intro⟩, step282662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193959 : Forces 13 101 12 [1,6,0,9,8,0,0,4,10,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x1344731431882c418820c2),(1,p 0x1134631418c6)] ?_
  decide +kernel

theorem step121578 : Forces 13 101 11 [1,6,0,9,8,0,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step193955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193956⟩, True.intro⟩, True.intro⟩, step193957⟩, step193958⟩, True.intro⟩, True.intro⟩, step193959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193960 : Forces 13 101 12 [1,6,0,9,8,0,0,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step193961 : Forces 13 101 12 [1,6,11,9,8,0,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step365276 : Forces 13 101 14 [1,6,0,9,8,11,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step365277 : Forces 13 101 14 [1,6,13,9,8,11,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step365278 : Forces 13 101 14 [1,6,0,9,8,11,13,4,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step365279 : Forces 13 101 14 [1,6,0,9,8,11,0,4,13,10,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step282664 : Forces 13 101 13 [1,6,0,9,8,11,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365278⟩, True.intro⟩, step365279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193962 : Forces 13 101 12 [1,6,0,9,8,11,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step282664
  decide +kernel

theorem step193963 : Forces 13 101 12 [1,6,0,9,8,0,11,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step193964 : Forces 13 101 12 [1,6,0,9,8,0,0,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step121579 : Forces 13 101 11 [1,6,0,9,8,0,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step193960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193961⟩, True.intro⟩, True.intro⟩, step193962⟩, step193963⟩, True.intro⟩, step193964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66365 : Forces 13 101 10 [1,6,0,9,8,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121575⟩, True.intro⟩, True.intro⟩, step121576⟩, step121577⟩, True.intro⟩, step121578⟩, step121579⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
