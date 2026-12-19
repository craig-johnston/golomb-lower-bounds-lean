import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32407 : Forces 13 101 9 [1,3,0,0,0,5,0,0,6,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69166 : Forces 13 101 10 [1,3,8,0,0,5,0,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62278a41852082902),(1,p 0x64c5a862d24d320e61e68841842082102),(1,p 0x3262d44d11ce61a2908)] ?_
  decide +kernel

theorem step69167 : Forces 13 101 10 [1,3,8,9,0,5,0,0,6,7,0,2] [] Required := by
  refine priced 10003 [(179,p 0x3262d4316932a9473111ca40c51862883142),(178,p 0x3262d431692aa94730f1ca40c51852882942),(179,p 0xc98b50c5a4aaa49cc3c62902946),(1607,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step69168 : Forces 13 101 10 [1,3,8,0,9,5,0,0,6,7,0,2] [] Required := by
  refine priced 9998 [(588,p 0x3262d4316932a94730939478c41862083102),(588,p 0xc96b5113c73982108),(1765,p 0x62d644739c2108)] ?_
  decide +kernel

theorem step69169 : Forces 13 101 10 [1,3,8,0,0,5,9,0,6,7,0,2] [] Required := by
  refine priced 8 [(1,p 0x3262d431692a4a0e25061e68a41842082102),(1,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step69170 : Forces 13 101 10 [1,3,8,0,0,5,0,9,6,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step69171 : Forces 13 101 10 [1,3,8,0,0,5,0,0,6,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32408 : Forces 13 101 9 [1,3,8,0,0,5,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step69166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69167⟩, step69168⟩, True.intro⟩, step69169⟩, step69170⟩, True.intro⟩, True.intro⟩, step69171⟩, True.intro⟩
  decide +kernel

theorem step69172 : Forces 13 101 10 [1,3,0,8,0,5,0,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step69173 : Forces 13 101 10 [1,3,9,8,0,5,0,0,6,7,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step126039 : Forces 13 101 11 [1,3,0,8,9,5,0,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step126040 : Forces 13 101 11 [1,3,10,8,9,5,0,0,6,7,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step199995 : Forces 13 101 12 [1,3,0,8,9,5,10,0,6,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step199996 : Forces 13 101 12 [1,3,11,8,9,5,10,0,6,7,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step199997 : Forces 13 101 12 [1,3,0,8,9,5,10,11,6,7,0,2] [] Required := by
  refine collision 4 7 7 10 24 ?_
  decide +kernel

theorem step199998 : Forces 13 101 12 [1,3,0,8,9,5,10,0,6,7,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step126041 : Forces 13 101 11 [1,3,0,8,9,5,10,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step199995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199997⟩, True.intro⟩, True.intro⟩, step199998⟩, True.intro⟩
  decide +kernel

theorem step126042 : Forces 13 101 11 [1,3,0,8,9,5,0,10,6,7,0,2] [] Required := by
  refine priced 12 [(1,p 0x19316a18b48c5a0a94730939439c834618830c2)] ?_
  decide +kernel

theorem step126043 : Forces 13 101 11 [1,3,0,8,9,5,0,0,6,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step69174 : Forces 13 101 10 [1,3,0,8,9,5,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step126039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126041⟩, step126042⟩, True.intro⟩, True.intro⟩, step126043⟩, True.intro⟩
  decide +kernel

theorem step69175 : Forces 13 101 10 [1,3,0,8,0,5,9,0,6,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step69176 : Forces 13 101 10 [1,3,0,8,0,5,0,9,6,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41524e622394834518828c2),(1,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step126044 : Forces 13 101 11 [1,3,0,8,0,5,0,0,6,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step126045 : Forces 13 101 11 [1,3,10,8,0,5,0,0,6,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step126046 : Forces 13 101 11 [1,3,0,8,10,5,0,0,6,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step290181 : Forces 13 101 13 [1,3,0,8,0,5,10,0,6,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290182 : Forces 13 101 13 [1,3,12,8,0,5,10,0,6,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step414396 : Forces 13 101 15 [1,3,0,8,12,5,10,0,6,7,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414397 : Forces 13 101 15 [1,3,14,8,12,5,10,0,6,7,9,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step414398 : Forces 13 101 15 [1,3,0,8,12,5,10,14,6,7,9,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step369544 : Forces 13 101 14 [1,3,0,8,12,5,10,0,6,7,9,2] [] Required := by
  refine splitGap ?_ step414396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290183 : Forces 13 101 13 [1,3,0,8,12,5,10,0,6,7,9,2] [] Required := by
  refine advance 8 10 ?_ step369544
  decide +kernel

theorem step290184 : Forces 13 101 13 [1,3,0,8,0,5,10,12,6,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step199999 : Forces 13 101 12 [1,3,0,8,0,5,10,0,6,7,9,2] [] Required := by
  refine splitGap ?_ step290181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290182⟩, True.intro⟩, step290183⟩, True.intro⟩, True.intro⟩, step290184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126047 : Forces 13 101 11 [1,3,0,8,0,5,10,0,6,7,9,2] [] Required := by
  refine advance 10 12 ?_ step199999
  decide +kernel

theorem step126048 : Forces 13 101 11 [1,3,0,8,0,5,0,10,6,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step69177 : Forces 13 101 10 [1,3,0,8,0,5,0,0,6,7,9,2] [] Required := by
  refine splitGap ?_ step126044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126045⟩, True.intro⟩, step126046⟩, True.intro⟩, step126047⟩, step126048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32409 : Forces 13 101 9 [1,3,0,8,0,5,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step69172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69173⟩, True.intro⟩, step69174⟩, True.intro⟩, step69175⟩, step69176⟩, True.intro⟩, True.intro⟩, step69177⟩, True.intro⟩
  decide +kernel

theorem step32410 : Forces 13 101 9 [1,3,0,0,8,5,0,0,6,7,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step32411 : Forces 13 101 9 [1,3,0,0,0,5,8,0,6,7,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step69178 : Forces 13 101 10 [1,3,0,0,0,5,0,8,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69179 : Forces 13 101 10 [1,3,9,0,0,5,0,8,6,7,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step69180 : Forces 13 101 10 [1,3,0,9,0,5,0,8,6,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41524e622394834518828c2),(1,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step69181 : Forces 13 101 10 [1,3,0,0,9,5,0,8,6,7,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step69182 : Forces 13 101 10 [1,3,0,0,0,5,9,8,6,7,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step69183 : Forces 13 101 10 [1,3,0,0,0,5,0,8,6,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step32412 : Forces 13 101 9 [1,3,0,0,0,5,0,8,6,7,0,2] [] Required := by
  refine splitGap ?_ step69178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69179⟩, step69180⟩, step69181⟩, True.intro⟩, step69182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69183⟩, True.intro⟩
  decide +kernel

theorem step69184 : Forces 13 101 10 [1,3,0,0,0,5,0,0,6,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69185 : Forces 13 101 10 [1,3,9,0,0,5,0,0,6,7,8,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step200000 : Forces 13 101 12 [1,3,0,9,0,5,0,0,6,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200001 : Forces 13 101 12 [1,3,11,9,0,5,0,0,6,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step200002 : Forces 13 101 12 [1,3,0,9,11,5,0,0,6,7,8,2] [] Required := by
  refine priced 4 [(1,p 0x1544739839ca24318818c2)] ?_
  decide +kernel

theorem step290185 : Forces 13 101 13 [1,3,0,9,0,5,11,0,6,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290186 : Forces 13 101 13 [1,3,12,9,0,5,11,0,6,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290187 : Forces 13 101 13 [1,3,0,9,12,5,11,0,6,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step290188 : Forces 13 101 13 [1,3,0,9,0,5,11,12,6,7,8,2] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step200003 : Forces 13 101 12 [1,3,0,9,0,5,11,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step290185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290186⟩, True.intro⟩, step290187⟩, True.intro⟩, True.intro⟩, step290188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200004 : Forces 13 101 12 [1,3,0,9,0,5,0,11,6,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step126049 : Forces 13 101 11 [1,3,0,9,0,5,0,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step200000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200001⟩, True.intro⟩, step200002⟩, True.intro⟩, step200003⟩, step200004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69186 : Forces 13 101 10 [1,3,0,9,0,5,0,0,6,7,8,2] [] Required := by
  refine advance 10 12 ?_ step126049
  decide +kernel

theorem step69187 : Forces 13 101 10 [1,3,0,0,9,5,0,0,6,7,8,2] [] Required := by
  refine priced 10000 [(769,p 0x5511ce60e728d24318818c2),(769,p 0x5511ce60e728d1c318818c2),(770,p 0x54f1ce60e728d1c318818c2),(769,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step69188 : Forces 13 101 10 [1,3,0,0,0,5,9,0,6,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x26420e3cb1c318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step69189 : Forces 13 101 10 [1,3,0,0,0,5,0,9,6,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step32413 : Forces 13 101 9 [1,3,0,0,0,5,0,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step69184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69185⟩, step69186⟩, step69187⟩, True.intro⟩, step69188⟩, step69189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14489 : Forces 13 101 8 [1,3,0,0,0,5,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step32407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32408⟩, step32409⟩, step32410⟩, True.intro⟩, step32411⟩, step32412⟩, True.intro⟩, True.intro⟩, step32413⟩, True.intro⟩
  decide +kernel

end Pure13L101
