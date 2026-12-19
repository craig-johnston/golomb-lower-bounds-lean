import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33354 : Forces 13 101 9 [1,3,6,0,0,0,7,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step33355 : Forces 13 101 9 [1,3,6,8,0,0,7,0,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step205080 : Forces 13 101 12 [1,3,6,0,8,0,7,0,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step205081 : Forces 13 101 12 [1,3,6,11,8,0,7,0,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d072a498a20c41061863083182),(104,p 0x3262d46592d072a498a1cc40e61863083182),(48,p 0x3262d46592d072a418a1cc40e61863083182),(19,p 0xc98b51964b41c89062873103986),(200,p 0xc98b51964b41c89062863103186),(200,p 0xc98b51964a41c89062863103186),(19,p 0xc98b5195ca41c89062863103186),(19,p 0x64c5a8cae420e4473143188),(57,p 0x3262d4657210722398a),(38,p 0x3262d4655210722398a),(19,p 0x3262d4555210722318a),(915,p 0x3262d455121071e318a)] ?_
  decide +kernel

theorem step296226 : Forces 13 101 13 [1,3,6,0,8,11,7,0,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step296227 : Forces 13 101 13 [1,3,6,12,8,11,7,0,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step296228 : Forces 13 101 13 [1,3,6,0,8,11,7,12,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step373517 : Forces 13 101 14 [1,3,6,0,8,11,7,0,12,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step373518 : Forces 13 101 14 [1,3,6,13,8,11,7,0,12,5,0,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step416334 : Forces 13 101 15 [1,3,6,0,8,11,7,13,12,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step416335 : Forces 13 101 15 [1,3,6,14,8,11,7,13,12,5,0,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step416336 : Forces 13 101 15 [1,3,6,0,8,11,7,13,12,5,14,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step373519 : Forces 13 101 14 [1,3,6,0,8,11,7,13,12,5,0,2] [] Required := by
  refine splitGap ?_ step416334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416336⟩, True.intro⟩
  decide +kernel

theorem step373520 : Forces 13 101 14 [1,3,6,0,8,11,7,0,12,5,13,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step296229 : Forces 13 101 13 [1,3,6,0,8,11,7,0,12,5,0,2] [] Required := by
  refine splitGap ?_ step373517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373519⟩, True.intro⟩, True.intro⟩, step373520⟩, True.intro⟩
  decide +kernel

theorem step296230 : Forces 13 101 13 [1,3,6,0,8,11,7,0,0,5,12,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step205082 : Forces 13 101 12 [1,3,6,0,8,11,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step296226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296228⟩, step296229⟩, True.intro⟩, step296230⟩, True.intro⟩
  decide +kernel

theorem step296231 : Forces 13 101 13 [1,3,6,0,8,0,7,11,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step296232 : Forces 13 101 13 [1,3,6,12,8,0,7,11,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step373521 : Forces 13 101 14 [1,3,6,0,8,12,7,11,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373522 : Forces 13 101 14 [1,3,6,13,8,12,7,11,0,5,0,2] [] Required := by
  refine collision 1 5 5 8 30 ?_
  decide +kernel

theorem step373523 : Forces 13 101 14 [1,3,6,0,8,12,7,11,13,5,0,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step373524 : Forces 13 101 14 [1,3,6,0,8,12,7,11,0,5,13,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step296233 : Forces 13 101 13 [1,3,6,0,8,12,7,11,0,5,0,2] [] Required := by
  refine splitGap ?_ step373521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373523⟩, True.intro⟩, step373524⟩, True.intro⟩
  decide +kernel

theorem step296234 : Forces 13 101 13 [1,3,6,0,8,0,7,11,12,5,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d244731458a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step373525 : Forces 13 101 14 [1,3,6,0,8,0,7,11,0,5,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step373526 : Forces 13 101 14 [1,3,6,13,8,0,7,11,0,5,12,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step373527 : Forces 13 101 14 [1,3,6,0,8,13,7,11,0,5,12,2] [] Required := by
  refine priced 10002 [(1429,p 0x5494a058841842082102),(2857,p 0xa4a42108)] ?_
  decide +kernel

theorem step373528 : Forces 13 101 14 [1,3,6,0,8,0,7,11,13,5,12,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step296235 : Forces 13 101 13 [1,3,6,0,8,0,7,11,0,5,12,2] [] Required := by
  refine splitGap ?_ step373525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373526⟩, True.intro⟩, step373527⟩, True.intro⟩, True.intro⟩, step373528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205083 : Forces 13 101 12 [1,3,6,0,8,0,7,11,0,5,0,2] [] Required := by
  refine splitGap ?_ step296231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296232⟩, True.intro⟩, step296233⟩, True.intro⟩, True.intro⟩, step296234⟩, True.intro⟩, step296235⟩, True.intro⟩
  decide +kernel

theorem step296236 : Forces 13 101 13 [1,3,6,0,8,0,7,0,11,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step296237 : Forces 13 101 13 [1,3,6,12,8,0,7,0,11,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step373529 : Forces 13 101 14 [1,3,6,0,8,12,7,0,11,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step373530 : Forces 13 101 14 [1,3,6,13,8,12,7,0,11,5,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step373531 : Forces 13 101 14 [1,3,6,0,8,12,7,13,11,5,0,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step373532 : Forces 13 101 14 [1,3,6,0,8,12,7,0,11,5,13,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step296238 : Forces 13 101 13 [1,3,6,0,8,12,7,0,11,5,0,2] [] Required := by
  refine splitGap ?_ step373529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373531⟩, True.intro⟩, True.intro⟩, step373532⟩, True.intro⟩
  decide +kernel

theorem step296239 : Forces 13 101 13 [1,3,6,0,8,0,7,12,11,5,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d244731458a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step296240 : Forces 13 101 13 [1,3,6,0,8,0,7,0,11,5,12,2] [] Required := by
  refine priced 10002 [(1429,p 0x2a4a0e3c731458a41842082102),(1428,p 0x22420e3c63142108)] ?_
  decide +kernel

theorem step205084 : Forces 13 101 12 [1,3,6,0,8,0,7,0,11,5,0,2] [] Required := by
  refine splitGap ?_ step296236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296237⟩, True.intro⟩, step296238⟩, True.intro⟩, step296239⟩, True.intro⟩, True.intro⟩, step296240⟩, True.intro⟩
  decide +kernel

theorem step205085 : Forces 13 101 12 [1,3,6,0,8,0,7,0,0,5,11,2] [] Required := by
  refine priced 10003 [(556,p 0xcaa4a0e44731458a41852082902),(1111,p 0xaa6420e3c731458841842082102),(2777,p 0x4c8420318c)] ?_
  decide +kernel

theorem step129958 : Forces 13 101 11 [1,3,6,0,8,0,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step205080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205081⟩, True.intro⟩, step205082⟩, True.intro⟩, step205083⟩, step205084⟩, True.intro⟩, step205085⟩, True.intro⟩
  decide +kernel

theorem step71648 : Forces 13 101 10 [1,3,6,0,8,0,7,0,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step129958
  decide +kernel

theorem step33356 : Forces 13 101 9 [1,3,6,0,8,0,7,0,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step71648
  decide +kernel

theorem step205086 : Forces 13 101 12 [1,3,6,0,0,8,7,0,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step205087 : Forces 13 101 12 [1,3,6,11,0,8,7,0,0,5,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d465529071483111ca40e51862883142),(1818,p 0xc98b5154c841c314a)] ?_
  decide +kernel

theorem step296241 : Forces 13 101 13 [1,3,6,0,11,8,7,0,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step296242 : Forces 13 101 13 [1,3,6,12,11,8,7,0,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e29061282884104206),(104,p 0x19316a32c96838a4184a0a),(48,p 0x19316a32c96838a418420a),(219,p 0x19316a32c968388418420a),(200,p 0x19316a32c948388418420a),(19,p 0x19316a32b948388418420a),(76,p 0xc98b5195c841c420c),(38,p 0xc98b51954841c420c),(19,p 0xc98b51554841c420c),(915,p 0x64c5a8aa2420e)] ?_
  decide +kernel

theorem step296243 : Forces 13 101 13 [1,3,6,0,11,8,7,12,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step373533 : Forces 13 101 14 [1,3,6,0,11,8,7,0,12,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step373534 : Forces 13 101 14 [1,3,6,13,11,8,7,0,12,5,0,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step416337 : Forces 13 101 15 [1,3,6,0,11,8,7,13,12,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step416338 : Forces 13 101 15 [1,3,6,14,11,8,7,13,12,5,0,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step416339 : Forces 13 101 15 [1,3,6,0,11,8,7,13,12,5,14,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step373535 : Forces 13 101 14 [1,3,6,0,11,8,7,13,12,5,0,2] [] Required := by
  refine splitGap ?_ step416337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416339⟩, True.intro⟩
  decide +kernel

theorem step373536 : Forces 13 101 14 [1,3,6,0,11,8,7,0,12,5,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step296244 : Forces 13 101 13 [1,3,6,0,11,8,7,0,12,5,0,2] [] Required := by
  refine splitGap ?_ step373533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373535⟩, True.intro⟩, True.intro⟩, step373536⟩, True.intro⟩
  decide +kernel

theorem step296245 : Forces 13 101 13 [1,3,6,0,11,8,7,0,0,5,12,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step205088 : Forces 13 101 12 [1,3,6,0,11,8,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step296241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296243⟩, step296244⟩, True.intro⟩, step296245⟩, True.intro⟩
  decide +kernel

theorem step205089 : Forces 13 101 12 [1,3,6,0,0,8,7,11,0,5,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(833,p 0x3262d45494a06922106),(833,p 0x94a4294a)] ?_
  decide +kernel

theorem step296246 : Forces 13 101 13 [1,3,6,0,0,8,7,0,11,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step296247 : Forces 13 101 13 [1,3,6,12,0,8,7,0,11,5,0,2] [] Required := by
  refine priced 10002 [(286,p 0x19316a18b49729071483111ca40c51862883142),(571,p 0x3262d431692a4a0e21061e3148),(1143,p 0xc98b51321071a2948)] ?_
  decide +kernel

theorem step373537 : Forces 13 101 14 [1,3,6,0,12,8,7,0,11,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step373538 : Forces 13 101 14 [1,3,6,13,12,8,7,0,11,5,0,2] [] Required := by
  refine priced 10002 [(50,p 0xc98b50c5a4c96838a418420a),(273,p 0xc98b50c5a4c94838a418420a),(299,p 0xc98b50c5a4c948389418420a),(50,p 0x64c5a862d264a41c420c),(149,p 0x19316a26420e),(895,p 0x19316a22420e),(100,p 0x64c5a84210)] ?_
  decide +kernel

theorem step373539 : Forces 13 101 14 [1,3,6,0,12,8,7,13,11,5,0,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step373540 : Forces 13 101 14 [1,3,6,0,12,8,7,0,11,5,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step296248 : Forces 13 101 13 [1,3,6,0,12,8,7,0,11,5,0,2] [] Required := by
  refine splitGap ?_ step373537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373539⟩, True.intro⟩, True.intro⟩, step373540⟩, True.intro⟩
  decide +kernel

theorem step296249 : Forces 13 101 13 [1,3,6,0,0,8,7,12,11,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d431691e58841842082102),(1,p 0x19316a1e58841842082102)] ?_
  decide +kernel

theorem step296250 : Forces 13 101 13 [1,3,6,0,0,8,7,0,11,5,12,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e21061e58841842082102),(1666,p 0x21081a2108)] ?_
  decide +kernel

theorem step205090 : Forces 13 101 12 [1,3,6,0,0,8,7,0,11,5,0,2] [] Required := by
  refine splitGap ?_ step296246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296247⟩, step296248⟩, True.intro⟩, True.intro⟩, step296249⟩, True.intro⟩, True.intro⟩, step296250⟩, True.intro⟩
  decide +kernel

theorem step205091 : Forces 13 101 12 [1,3,6,0,0,8,7,0,0,5,11,2] [] Required := by
  refine priced 2 [(1,p 0x55121071a2108)] ?_
  decide +kernel

theorem step129959 : Forces 13 101 11 [1,3,6,0,0,8,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step205086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205087⟩, step205088⟩, True.intro⟩, True.intro⟩, step205089⟩, step205090⟩, True.intro⟩, step205091⟩, True.intro⟩
  decide +kernel

theorem step71649 : Forces 13 101 10 [1,3,6,0,0,8,7,0,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step129959
  decide +kernel

theorem step33357 : Forces 13 101 9 [1,3,6,0,0,8,7,0,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step71649
  decide +kernel

theorem step33358 : Forces 13 101 9 [1,3,6,0,0,0,7,8,0,5,0,2] [] Required := by
  refine priced 11 [(2,p 0x64c5a8a94940949c89e58841842082102),(1,p 0xc96b5094a46962108),(2,p 0x294a)] ?_
  decide +kernel

theorem step33359 : Forces 13 101 9 [1,3,6,0,0,0,7,0,8,5,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d254a41c89e68a41852082902),(833,p 0x64c5a862d254941c89e58841842082102),(417,p 0x64c5a862d254941c79e58841842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step33360 : Forces 13 101 9 [1,3,6,0,0,0,7,0,0,5,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step14703 : Forces 13 101 8 [1,3,6,0,0,0,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33355⟩, step33356⟩, step33357⟩, True.intro⟩, step33358⟩, step33359⟩, True.intro⟩, step33360⟩, True.intro⟩
  decide +kernel

theorem step33361 : Forces 13 101 9 [1,3,6,0,0,0,0,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step33362 : Forces 13 101 9 [1,3,6,8,0,0,0,7,0,5,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94941344d18a40a51852882942),(2,p 0xc98b51529282689a2948),(3,p 0xc98b51325282279a2948),(2,p 0xc98b5132528227962948)] ?_
  decide +kernel

theorem step205092 : Forces 13 101 12 [1,3,6,0,8,0,0,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step205093 : Forces 13 101 12 [1,3,6,11,8,0,0,7,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0baa498a20c41061863083182),(104,p 0x3262d464c4a0baa498a1cc40e61863083182),(48,p 0x3262d464c4a0baa418a1cc40e61863083182),(19,p 0xc98b51931282e89062873103986),(200,p 0xc98b51931282e89062863103186),(200,p 0xc98b51931282a89062863103186),(19,p 0xc98b5192d282a89062863103186),(19,p 0x64c5a8c9694114473143188),(57,p 0x3262d464b4a08a2398a),(38,p 0x3262d464a4a08a2398a),(19,p 0x3262d454a4a08a2318a),(915,p 0xc98b50a4a489e318a)] ?_
  decide +kernel

theorem step296251 : Forces 13 101 13 [1,3,6,0,8,11,0,7,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step296252 : Forces 13 101 13 [1,3,6,12,8,11,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step296253 : Forces 13 101 13 [1,3,6,0,8,11,12,7,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step296254 : Forces 13 101 13 [1,3,6,0,8,11,0,7,12,5,0,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step296255 : Forces 13 101 13 [1,3,6,0,8,11,0,7,0,5,12,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step205094 : Forces 13 101 12 [1,3,6,0,8,11,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step296251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296252⟩, True.intro⟩, True.intro⟩, step296253⟩, True.intro⟩, step296254⟩, True.intro⟩, step296255⟩, True.intro⟩
  decide +kernel

theorem step296256 : Forces 13 101 13 [1,3,6,0,8,0,11,7,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step296257 : Forces 13 101 13 [1,3,6,12,8,0,11,7,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step373541 : Forces 13 101 14 [1,3,6,0,8,12,11,7,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373542 : Forces 13 101 14 [1,3,6,13,8,12,11,7,0,5,0,2] [] Required := by
  refine collision 1 5 5 8 30 ?_
  decide +kernel

theorem step373543 : Forces 13 101 14 [1,3,6,0,8,12,11,7,13,5,0,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step373544 : Forces 13 101 14 [1,3,6,0,8,12,11,7,0,5,13,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step296258 : Forces 13 101 13 [1,3,6,0,8,12,11,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step373541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373543⟩, True.intro⟩, step373544⟩, True.intro⟩
  decide +kernel

theorem step296259 : Forces 13 101 13 [1,3,6,0,8,0,11,7,12,5,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d244731458a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step373545 : Forces 13 101 14 [1,3,6,0,8,0,11,7,0,5,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step373546 : Forces 13 101 14 [1,3,6,13,8,0,11,7,0,5,12,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step437273 : Forces 13 101 16 [1,3,6,0,8,13,11,7,0,5,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step437274 : Forces 13 101 16 [1,3,6,15,8,13,11,7,0,5,12,2] [] Required := by
  refine collision 1 4 5 7 24 ?_
  decide +kernel

theorem step437275 : Forces 13 101 16 [1,3,6,0,8,13,11,7,15,5,12,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step416340 : Forces 13 101 15 [1,3,6,0,8,13,11,7,0,5,12,2] [] Required := by
  refine splitGap ?_ step437273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373547 : Forces 13 101 14 [1,3,6,0,8,13,11,7,0,5,12,2] [] Required := by
  refine advance 10 12 ?_ step416340
  decide +kernel

theorem step373548 : Forces 13 101 14 [1,3,6,0,8,0,11,7,13,5,12,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step296260 : Forces 13 101 13 [1,3,6,0,8,0,11,7,0,5,12,2] [] Required := by
  refine splitGap ?_ step373545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373546⟩, True.intro⟩, step373547⟩, True.intro⟩, True.intro⟩, step373548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205095 : Forces 13 101 12 [1,3,6,0,8,0,11,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step296256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296257⟩, True.intro⟩, step296258⟩, True.intro⟩, True.intro⟩, step296259⟩, True.intro⟩, step296260⟩, True.intro⟩
  decide +kernel

theorem step205096 : Forces 13 101 12 [1,3,6,0,8,0,0,7,11,5,0,2] [] Required := by
  refine priced 10000 [(1071,p 0x3262d4316918b41544831468a41852082902),(358,p 0xc98b5113463142108),(714,p 0x1e318c)] ?_
  decide +kernel

theorem step205097 : Forces 13 101 12 [1,3,6,0,8,0,0,7,0,5,11,2] [] Required := by
  refine priced 5 [(1,p 0xa9494113c631458841842082102),(1,p 0x25291e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step129960 : Forces 13 101 11 [1,3,6,0,8,0,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step205092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205093⟩, True.intro⟩, step205094⟩, step205095⟩, True.intro⟩, step205096⟩, True.intro⟩, step205097⟩, True.intro⟩
  decide +kernel

theorem step71650 : Forces 13 101 10 [1,3,6,0,8,0,0,7,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step129960
  decide +kernel

theorem step33363 : Forces 13 101 9 [1,3,6,0,8,0,0,7,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step71650
  decide +kernel

theorem step33364 : Forces 13 101 9 [1,3,6,0,0,8,0,7,0,5,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x64c5a8a94941120e61a58841842082102),(833,p 0x19316a2a4a504473986922106),(833,p 0x12948739c294a),(2500,p 0x294a)] ?_
  decide +kernel

theorem step33365 : Forces 13 101 9 [1,3,6,0,0,0,8,7,0,5,0,2] [] Required := by
  refine priced 11 [(2,p 0x64c5a8a94940949c89e58841842082102),(1,p 0xc96b5094a46962108),(2,p 0x294a)] ?_
  decide +kernel

theorem step33366 : Forces 13 101 9 [1,3,6,0,0,0,0,7,8,5,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692689e68a41842082102),(834,p 0x3262d431692279a58841842082102),(2500,p 0x79a294a)] ?_
  decide +kernel

theorem step33367 : Forces 13 101 9 [1,3,6,0,0,0,0,7,0,5,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step14704 : Forces 13 101 8 [1,3,6,0,0,0,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step33361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33362⟩, step33363⟩, step33364⟩, step33365⟩, True.intro⟩, step33366⟩, True.intro⟩, step33367⟩, True.intro⟩
  decide +kernel

theorem step14705 : Forces 13 101 8 [1,3,6,0,0,0,0,0,7,5,0,2] [] Required := by
  refine priced 10002 [(714,p 0xc98b50c5a4aa689e68a41852082902),(715,p 0xc98b50c5a4aa689e58841842082102),(1428,p 0x2d6b2279a294a)] ?_
  decide +kernel

theorem step14706 : Forces 13 101 8 [1,3,6,0,0,0,0,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step14707 : Forces 13 101 8 [1,3,0,6,0,0,0,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step14708 : Forces 13 101 8 [1,3,7,6,0,0,0,0,0,5,0,2] [] Required := by
  refine priced 9999 [(251,p 0xc98b5196554d118a40c51862882942),(171,p 0xc98b5196534d118a40c51862882942),(251,p 0xc98b51955344f14a40a51852882942),(164,p 0x64c5a8ca69a278a520528c2944),(178,p 0x19316a2a9a689e2948),(105,p 0x19316a2a9a289a2948),(171,p 0x64c5a8aa68a2314a),(181,p 0x64c5a8aa689e314a),(101,p 0x64c5a89a689e314a),(4,p 0x64c5a89a289e314a),(177,p 0x64b5a89a289e314a),(321,p 0x18b5894a479a294a)] ?_
  decide +kernel

end Pure13L101
