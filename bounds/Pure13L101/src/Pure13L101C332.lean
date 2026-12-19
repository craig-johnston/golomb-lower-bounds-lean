import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12094 : Forces 13 101 8 [1,5,0,4,0,2,0,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step12095 : Forces 13 101 8 [1,5,7,4,0,2,0,0,0,0,0,3] [] Required := by
  refine priced 9998 [(86,p 0xcb2caa992731120a40e51872883942),(173,p 0x32cb2aa649cc3c62903146),(172,p 0x1965955320e61e3148),(172,p 0x1965755320e61e3148),(345,p 0x1965555120e61a3148),(345,p 0x196554d120e61a3148),(948,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step12096 : Forces 13 101 8 [1,5,0,4,7,2,0,0,0,0,0,3] [] Required := by
  refine priced 10000 [(152,p 0xcb2cb2a94730939441c834618830c2),(681,p 0xcb2caa992730839441c834618830c2),(606,p 0x32caa89e39cc),(1137,p 0x32aa64210)] ?_
  decide +kernel

theorem step12097 : Forces 13 101 8 [1,5,0,4,0,2,7,0,0,0,0,3] [] Required := by
  refine priced 10002 [(1000,p 0xcb2caa4a0e25061e394824418820c2),(667,p 0xcb2aa6420e21061e394824418820c2),(333,p 0x64a5284210)] ?_
  decide +kernel

theorem step26640 : Forces 13 101 9 [1,5,0,4,0,2,0,7,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step26641 : Forces 13 101 9 [1,5,8,4,0,2,0,7,0,0,0,3] [] Required := by
  refine priced 9999 [(370,p 0x65964c4a0992730f18a40c51862883142),(371,p 0xcb2a94941120e61a3148),(740,p 0xcb2a92941120e61a2948),(371,p 0x32baa4a50447398314a),(370,p 0x32aa64a50447398314a),(371,p 0x32aa64a503c7398314a)] ?_
  decide +kernel

theorem step26642 : Forces 13 101 9 [1,5,0,4,8,2,0,7,0,0,0,3] [] Required := by
  refine priced 9997 [(649,p 0x65964c4a0a94730939441c83c618830c2),(130,p 0x65964a4a0890730839439c834618830c2)] ?_
  decide +kernel

theorem step26643 : Forces 13 101 9 [1,5,0,4,0,2,8,7,0,0,0,3] [] Required := by
  refine priced 9996 [(256,p 0x65964c4a0624e31262649483c718838c2),(577,p 0x6595ca4a04a4e25261e314824418820c2),(449,p 0x1965525281e314824418820c2),(897,p 0x2e5294)] ?_
  decide +kernel

theorem step26644 : Forces 13 101 9 [1,5,0,4,0,2,0,7,8,0,0,3] [] Required := by
  refine priced 84 [(3,p 0x659314918a41528e622414834618830c2),(1,p 0x659314918a41324e622394834618830c2),(5,p 0x659314914a41324e61e314824418820c2),(1,p 0x659314914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step58072 : Forces 13 101 10 [1,5,0,4,0,2,0,7,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58073 : Forces 13 101 10 [1,5,9,4,0,2,0,7,0,8,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step58074 : Forces 13 101 10 [1,5,0,4,9,2,0,7,0,8,0,3] [] Required := by
  refine priced 5001 [(345,p 0x3262d464c4a0a94730939439c834618830c2),(172,p 0x19316a2a4a5044839839ca1c318818c2),(345,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step58075 : Forces 13 101 10 [1,5,0,4,0,2,9,7,0,8,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d464a4a04a4e252622394824418820c2),(167,p 0x3262d464a4a04a4e25261e314824418820c2),(667,p 0xc98b51525281e314824418820c2),(1333,p 0x5ad6)] ?_
  decide +kernel

theorem step58076 : Forces 13 101 10 [1,5,0,4,0,2,0,7,9,8,0,3] [] Required := by
  refine priced 10002 [(179,p 0x3262d4316918b41528e622414834618830c2),(178,p 0x3262d4316918b41524e622394834618830c2),(179,p 0x3262d4316918b41524e622394834418820c2),(714,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step110389 : Forces 13 101 11 [1,5,0,4,0,2,0,7,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110390 : Forces 13 101 11 [1,5,10,4,0,2,0,7,0,8,9,3] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step110391 : Forces 13 101 11 [1,5,0,4,10,2,0,7,0,8,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110392 : Forces 13 101 11 [1,5,0,4,0,2,10,7,0,8,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110393 : Forces 13 101 11 [1,5,0,4,0,2,0,7,10,8,9,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step58077 : Forces 13 101 10 [1,5,0,4,0,2,0,7,0,8,9,3] [] Required := by
  refine splitGap ?_ step110389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110390⟩, True.intro⟩, step110391⟩, True.intro⟩, step110392⟩, True.intro⟩, step110393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26645 : Forces 13 101 9 [1,5,0,4,0,2,0,7,0,8,0,3] [] Required := by
  refine splitGap ?_ step58072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58073⟩, True.intro⟩, step58074⟩, True.intro⟩, step58075⟩, True.intro⟩, step58076⟩, True.intro⟩, step58077⟩, True.intro⟩
  decide +kernel

theorem step58078 : Forces 13 101 10 [1,5,0,4,0,2,0,7,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58079 : Forces 13 101 10 [1,5,9,4,0,2,0,7,0,0,8,3] [] Required := by
  refine priced 10003 [(385,p 0x1964c4a099273111ca40c51862883142),(384,p 0x32b92941120e61a3148),(1154,p 0x32a92941120e61a2948)] ?_
  decide +kernel

theorem step58080 : Forces 13 101 10 [1,5,0,4,9,2,0,7,0,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step58081 : Forces 13 101 10 [1,5,0,4,0,2,9,7,0,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58082 : Forces 13 101 10 [1,5,0,4,0,2,0,7,9,0,8,3] [] Required := by
  refine priced 10003 [(556,p 0x19314918a41528e622394834618830c2),(555,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step110394 : Forces 13 101 11 [1,5,0,4,0,2,0,7,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110395 : Forces 13 101 11 [1,5,10,4,0,2,0,7,0,9,8,3] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step110396 : Forces 13 101 11 [1,5,0,4,10,2,0,7,0,9,8,3] [] Required := by
  refine priced 9998 [(556,p 0x64c4a0a94730939441c834618830c2),(277,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step110397 : Forces 13 101 11 [1,5,0,4,0,2,10,7,0,9,8,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step110398 : Forces 13 101 11 [1,5,0,4,0,2,0,7,10,9,8,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step58083 : Forces 13 101 10 [1,5,0,4,0,2,0,7,0,9,8,3] [] Required := by
  refine splitGap ?_ step110394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110395⟩, True.intro⟩, step110396⟩, True.intro⟩, step110397⟩, True.intro⟩, step110398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26646 : Forces 13 101 9 [1,5,0,4,0,2,0,7,0,0,8,3] [] Required := by
  refine splitGap ?_ step58078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58079⟩, True.intro⟩, step58080⟩, True.intro⟩, step58081⟩, True.intro⟩, step58082⟩, step58083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12098 : Forces 13 101 8 [1,5,0,4,0,2,0,7,0,0,0,3] [] Required := by
  refine splitGap ?_ step26640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26641⟩, True.intro⟩, step26642⟩, True.intro⟩, step26643⟩, True.intro⟩, step26644⟩, step26645⟩, step26646⟩, True.intro⟩
  decide +kernel

theorem step12099 : Forces 13 101 8 [1,5,0,4,0,2,0,0,7,0,0,3] [] Required := by
  refine priced 8 [(1,p 0xcb262925d324e61e394834418820c2)] ?_
  decide +kernel

theorem step26647 : Forces 13 101 9 [1,5,0,4,0,2,0,0,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step26648 : Forces 13 101 9 [1,5,8,4,0,2,0,0,0,7,0,3] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb2b96731320a40e51862883142),(128,p 0x64c5a8cb2b96731120a40c51862883142),(45,p 0x64c5a8cb2a9473111ca40c51862883142),(21,p 0x19316a32ca241cc4472903146),(12,p 0xc98b51965120e6223148),(145,p 0xc98b51965120e61e3148),(160,p 0xc98b51955120e61e3148),(780,p 0xc98b51755120e61e3148),(20,p 0xc98b5174d120e61e3148),(140,p 0xc98b51745120e61e3148),(66,p 0x3262d44d1448398314a),(140,p 0x3262d44d13c7398314a)] ?_
  decide +kernel

theorem step26649 : Forces 13 101 9 [1,5,0,4,8,2,0,0,0,7,0,3] [] Required := by
  refine priced 10006 [(79,p 0x64c5a8cb2c96730a39449c83c718838c2),(735,p 0x64c5a8cb2992730839439c834618830c2),(866,p 0x192d6a2689e39cc),(289,p 0x316b264210),(78,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step26650 : Forces 13 101 9 [1,5,0,4,0,2,8,0,0,7,0,3] [] Required := by
  refine priced 10002 [(1000,p 0x64c5a8caa4a0e25061e394824418820c2),(667,p 0x64c5a8aa6420e21061e394824418820c2),(333,p 0xb5ac4210)] ?_
  decide +kernel

theorem step58084 : Forces 13 101 10 [1,5,0,4,0,2,0,8,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58085 : Forces 13 101 10 [1,5,9,4,0,2,0,8,0,7,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step58086 : Forces 13 101 10 [1,5,0,4,9,2,0,8,0,7,0,3] [] Required := by
  refine priced 9998 [(641,p 0x3262d464c4a0a94730939441c83c618830c2),(128,p 0x3262d45c94a0890730839439c83c618830c2)] ?_
  decide +kernel

theorem step58087 : Forces 13 101 10 [1,5,0,4,0,2,9,8,0,7,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d464a4a04a4e252622394824418820c2),(167,p 0x3262d464a4a04a4e25261e314824418820c2),(667,p 0xc98b51525281e314824418820c2),(1333,p 0x5ad6)] ?_
  decide +kernel

theorem step58088 : Forces 13 101 10 [1,5,0,4,0,2,0,8,9,7,0,3] [] Required := by
  refine priced 10002 [(179,p 0x3262d4316918b41528e622414834618830c2),(178,p 0x3262d4316918b41524e622394834618830c2),(179,p 0x3262d4316918b41524e622394834418820c2),(714,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step110399 : Forces 13 101 11 [1,5,0,4,0,2,0,8,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110400 : Forces 13 101 11 [1,5,10,4,0,2,0,8,0,7,9,3] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step110401 : Forces 13 101 11 [1,5,0,4,10,2,0,8,0,7,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110402 : Forces 13 101 11 [1,5,0,4,0,2,10,8,0,7,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110403 : Forces 13 101 11 [1,5,0,4,0,2,0,8,10,7,9,3] [] Required := by
  refine priced 42 [(2,p 0x1528e622414834618830c2),(2,p 0x1324e61e314824418820c2),(1,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step58089 : Forces 13 101 10 [1,5,0,4,0,2,0,8,0,7,9,3] [] Required := by
  refine splitGap ?_ step110399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110400⟩, True.intro⟩, step110401⟩, True.intro⟩, step110402⟩, True.intro⟩, step110403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26651 : Forces 13 101 9 [1,5,0,4,0,2,0,8,0,7,0,3] [] Required := by
  refine splitGap ?_ step58084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58085⟩, True.intro⟩, step58086⟩, True.intro⟩, step58087⟩, True.intro⟩, step58088⟩, True.intro⟩, step58089⟩, True.intro⟩
  decide +kernel

theorem step26652 : Forces 13 101 9 [1,5,0,4,0,2,0,0,8,7,0,3] [] Required := by
  refine priced 10002 [(109,p 0x64c5a862d265930e626414834618830c2),(108,p 0x64c5a862d265528e626414834618830c2),(218,p 0x64c5a862d255120e61e394824418820c2),(869,p 0x64c5a862d255120e61e314824418820c2),(218,p 0x64c5a862d255120e61e314824318818c2)] ?_
  decide +kernel

theorem step58090 : Forces 13 101 10 [1,5,0,4,0,2,0,0,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58091 : Forces 13 101 10 [1,5,9,4,0,2,0,0,0,7,8,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step58092 : Forces 13 101 10 [1,5,0,4,9,2,0,0,0,7,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step58093 : Forces 13 101 10 [1,5,0,4,0,2,9,0,0,7,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step110404 : Forces 13 101 11 [1,5,0,4,0,2,0,9,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110405 : Forces 13 101 11 [1,5,10,4,0,2,0,9,0,7,8,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step110406 : Forces 13 101 11 [1,5,0,4,10,2,0,9,0,7,8,3] [] Required := by
  refine priced 9998 [(556,p 0x64c4a0a94730939441c834618830c2),(277,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step355224 : Forces 13 101 14 [1,5,0,4,0,2,10,9,0,7,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step355225 : Forces 13 101 14 [1,5,13,4,0,2,10,9,0,7,8,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355226 : Forces 13 101 14 [1,5,0,4,13,2,10,9,0,7,8,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step355227 : Forces 13 101 14 [1,5,0,4,0,2,10,9,13,7,8,3] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step265342 : Forces 13 101 13 [1,5,0,4,0,2,10,9,0,7,8,3] [] Required := by
  refine splitGap ?_ step355224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355225⟩, True.intro⟩, step355226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177401 : Forces 13 101 12 [1,5,0,4,0,2,10,9,0,7,8,3] [] Required := by
  refine advance 5 7 ?_ step265342
  decide +kernel

theorem step110407 : Forces 13 101 11 [1,5,0,4,0,2,10,9,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step177401
  decide +kernel

theorem step110408 : Forces 13 101 11 [1,5,0,4,0,2,0,9,10,7,8,3] [] Required := by
  refine priced 42 [(2,p 0x1528e622414834618830c2),(2,p 0x1324e61e314824418820c2),(1,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step58094 : Forces 13 101 10 [1,5,0,4,0,2,0,9,0,7,8,3] [] Required := by
  refine splitGap ?_ step110404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110405⟩, True.intro⟩, step110406⟩, True.intro⟩, step110407⟩, True.intro⟩, step110408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58095 : Forces 13 101 10 [1,5,0,4,0,2,0,0,9,7,8,3] [] Required := by
  refine priced 10005 [(152,p 0x6572ce626414834618830c2),(151,p 0x5d324e622394824418820c2),(1212,p 0x55120e61e314824418820c2),(152,p 0x44f1ce61a3148)] ?_
  decide +kernel

theorem step26653 : Forces 13 101 9 [1,5,0,4,0,2,0,0,0,7,8,3] [] Required := by
  refine splitGap ?_ step58090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58091⟩, True.intro⟩, step58092⟩, True.intro⟩, step58093⟩, step58094⟩, step58095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12100 : Forces 13 101 8 [1,5,0,4,0,2,0,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step26647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26648⟩, True.intro⟩, step26649⟩, True.intro⟩, step26650⟩, step26651⟩, step26652⟩, True.intro⟩, step26653⟩, True.intro⟩
  decide +kernel

theorem step26654 : Forces 13 101 9 [1,5,0,4,0,2,0,0,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step26655 : Forces 13 101 9 [1,5,8,4,0,2,0,0,0,0,7,3] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step26656 : Forces 13 101 9 [1,5,0,4,8,2,0,0,0,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step26657 : Forces 13 101 9 [1,5,0,4,0,2,8,0,0,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step58096 : Forces 13 101 10 [1,5,0,4,0,2,0,8,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58097 : Forces 13 101 10 [1,5,9,4,0,2,0,8,0,0,7,3] [] Required := by
  refine priced 10003 [(385,p 0x1964c4a099273111ca40c51862883142),(384,p 0x32b92941120e61a3148),(1154,p 0x32a92941120e61a2948)] ?_
  decide +kernel

theorem step58098 : Forces 13 101 10 [1,5,0,4,9,2,0,8,0,0,7,3] [] Required := by
  refine priced 51 [(3,p 0x1964c4a0a94730939441c83c618830c2),(1,p 0x1964c4a0992730839439c834618830c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step265343 : Forces 13 101 13 [1,5,0,4,0,2,9,8,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step265344 : Forces 13 101 13 [1,5,12,4,0,2,9,8,0,0,7,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step265345 : Forces 13 101 13 [1,5,0,4,12,2,9,8,0,0,7,3] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a483c718838c2),(1250,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step265346 : Forces 13 101 13 [1,5,0,4,0,2,9,8,12,0,7,3] [] Required := by
  refine priced 9996 [(106,p 0xc98a48c520628e314626494844718838c2),(958,p 0x32629229481e394824418820c2),(425,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step265347 : Forces 13 101 13 [1,5,0,4,0,2,9,8,0,12,7,3] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step177402 : Forces 13 101 12 [1,5,0,4,0,2,9,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step265343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265344⟩, True.intro⟩, step265345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265346⟩, step265347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110409 : Forces 13 101 11 [1,5,0,4,0,2,9,8,0,0,7,3] [] Required := by
  refine advance 5 7 ?_ step177402
  decide +kernel

theorem step58099 : Forces 13 101 10 [1,5,0,4,0,2,9,8,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110409
  decide +kernel

theorem step177403 : Forces 13 101 12 [1,5,0,4,0,2,0,8,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177404 : Forces 13 101 12 [1,5,11,4,0,2,0,8,9,0,7,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step177405 : Forces 13 101 12 [1,5,0,4,11,2,0,8,9,0,7,3] [] Required := by
  refine collision 3 6 7 9 17 ?_
  decide +kernel

theorem step177406 : Forces 13 101 12 [1,5,0,4,0,2,11,8,9,0,7,3] [] Required := by
  refine priced 9997 [(270,p 0xc98a48c520528e29462649483c618830c2),(901,p 0x32629229481e314824418820c2),(180,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step265348 : Forces 13 101 13 [1,5,0,4,0,2,0,8,9,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265349 : Forces 13 101 13 [1,5,12,4,0,2,0,8,9,11,7,3] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step265350 : Forces 13 101 13 [1,5,0,4,12,2,0,8,9,11,7,3] [] Required := by
  refine collision 3 6 9 11 18 ?_
  decide +kernel

theorem step265351 : Forces 13 101 13 [1,5,0,4,0,2,12,8,9,11,7,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step177407 : Forces 13 101 12 [1,5,0,4,0,2,0,8,9,11,7,3] [] Required := by
  refine splitGap ?_ step265348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265349⟩, True.intro⟩, step265350⟩, True.intro⟩, step265351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110410 : Forces 13 101 11 [1,5,0,4,0,2,0,8,9,0,7,3] [] Required := by
  refine splitGap ?_ step177403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177404⟩, True.intro⟩, step177405⟩, True.intro⟩, step177406⟩, True.intro⟩, True.intro⟩, step177407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58100 : Forces 13 101 10 [1,5,0,4,0,2,0,8,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110410
  decide +kernel

theorem step177408 : Forces 13 101 12 [1,5,0,4,0,2,0,8,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177409 : Forces 13 101 12 [1,5,11,4,0,2,0,8,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step177410 : Forces 13 101 12 [1,5,0,4,11,2,0,8,0,9,7,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step177411 : Forces 13 101 12 [1,5,0,4,0,2,11,8,0,9,7,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step177412 : Forces 13 101 12 [1,5,0,4,0,2,0,8,11,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step110411 : Forces 13 101 11 [1,5,0,4,0,2,0,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step177408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177409⟩, True.intro⟩, step177410⟩, True.intro⟩, step177411⟩, True.intro⟩, step177412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58101 : Forces 13 101 10 [1,5,0,4,0,2,0,8,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step110411
  decide +kernel

theorem step26658 : Forces 13 101 9 [1,5,0,4,0,2,0,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step58096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58097⟩, True.intro⟩, step58098⟩, True.intro⟩, step58099⟩, True.intro⟩, step58100⟩, step58101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58102 : Forces 13 101 10 [1,5,0,4,0,2,0,0,8,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58103 : Forces 13 101 10 [1,5,9,4,0,2,0,0,8,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step58104 : Forces 13 101 10 [1,5,0,4,9,2,0,0,8,0,7,3] [] Required := by
  refine priced 10002 [(556,p 0x19314932a94730939441c83c618830c2),(185,p 0x19314932992730839439c834618830c2),(92,p 0x19314926890730739439c824418820c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step58105 : Forces 13 101 10 [1,5,0,4,0,2,9,0,8,0,7,3] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step177413 : Forces 13 101 12 [1,5,0,4,0,2,0,9,8,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177414 : Forces 13 101 12 [1,5,11,4,0,2,0,9,8,0,7,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step177415 : Forces 13 101 12 [1,5,0,4,11,2,0,9,8,0,7,3] [] Required := by
  refine collision 3 6 7 9 17 ?_
  decide +kernel

theorem step177416 : Forces 13 101 12 [1,5,0,4,0,2,11,9,8,0,7,3] [] Required := by
  refine priced 9997 [(270,p 0xc98a48c520528e29462649483c618830c2),(901,p 0x32629229481e314824418820c2),(180,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step177417 : Forces 13 101 12 [1,5,0,4,0,2,0,9,8,11,7,3] [] Required := by
  refine priced 8 [(1,p 0x1324e61e394834418820c2)] ?_
  decide +kernel

theorem step110412 : Forces 13 101 11 [1,5,0,4,0,2,0,9,8,0,7,3] [] Required := by
  refine splitGap ?_ step177413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177414⟩, True.intro⟩, step177415⟩, True.intro⟩, step177416⟩, True.intro⟩, True.intro⟩, step177417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58106 : Forces 13 101 10 [1,5,0,4,0,2,0,9,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110412
  decide +kernel

theorem step177418 : Forces 13 101 12 [1,5,0,4,0,2,0,0,8,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177419 : Forces 13 101 12 [1,5,11,4,0,2,0,0,8,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step177420 : Forces 13 101 12 [1,5,0,4,11,2,0,0,8,9,7,3] [] Required := by
  refine collision 3 6 8 10 17 ?_
  decide +kernel

theorem step177421 : Forces 13 101 12 [1,5,0,4,0,2,11,0,8,9,7,3] [] Required := by
  refine priced 10002 [(1111,p 0x2a4a0e25061e394824418820c2),(556,p 0x26420e21061e394824418820c2)] ?_
  decide +kernel

theorem step177422 : Forces 13 101 12 [1,5,0,4,0,2,0,11,8,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step110413 : Forces 13 101 11 [1,5,0,4,0,2,0,0,8,9,7,3] [] Required := by
  refine splitGap ?_ step177418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177419⟩, True.intro⟩, step177420⟩, True.intro⟩, step177421⟩, step177422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58107 : Forces 13 101 10 [1,5,0,4,0,2,0,0,8,9,7,3] [] Required := by
  refine advance 10 12 ?_ step110413
  decide +kernel

theorem step26659 : Forces 13 101 9 [1,5,0,4,0,2,0,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step58102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58103⟩, True.intro⟩, step58104⟩, True.intro⟩, step58105⟩, step58106⟩, True.intro⟩, step58107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58108 : Forces 13 101 10 [1,5,0,4,0,2,0,0,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58109 : Forces 13 101 10 [1,5,9,4,0,2,0,0,0,8,7,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step58110 : Forces 13 101 10 [1,5,0,4,9,2,0,0,0,8,7,3] [] Required := by
  refine collision 3 6 9 11 15 ?_
  decide +kernel

theorem step58111 : Forces 13 101 10 [1,5,0,4,0,2,9,0,0,8,7,3] [] Required := by
  refine priced 10003 [(556,p 0xcaa4a0e25061e394824418820c2),(1111,p 0xca6420e21061e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step177423 : Forces 13 101 12 [1,5,0,4,0,2,0,9,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177424 : Forces 13 101 12 [1,5,11,4,0,2,0,9,0,8,7,3] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step177425 : Forces 13 101 12 [1,5,0,4,11,2,0,9,0,8,7,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step265352 : Forces 13 101 13 [1,5,0,4,0,2,11,9,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step265353 : Forces 13 101 13 [1,5,12,4,0,2,11,9,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step265354 : Forces 13 101 13 [1,5,0,4,12,2,11,9,0,8,7,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step265355 : Forces 13 101 13 [1,5,0,4,0,2,11,9,12,8,7,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step177426 : Forces 13 101 12 [1,5,0,4,0,2,11,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step265352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265353⟩, True.intro⟩, step265354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265356 : Forces 13 101 13 [1,5,0,4,0,2,0,9,11,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265357 : Forces 13 101 13 [1,5,12,4,0,2,0,9,11,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step265358 : Forces 13 101 13 [1,5,0,4,12,2,0,9,11,8,7,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step265359 : Forces 13 101 13 [1,5,0,4,0,2,12,9,11,8,7,3] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step177427 : Forces 13 101 12 [1,5,0,4,0,2,0,9,11,8,7,3] [] Required := by
  refine splitGap ?_ step265356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265357⟩, True.intro⟩, step265358⟩, True.intro⟩, step265359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110414 : Forces 13 101 11 [1,5,0,4,0,2,0,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step177423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177424⟩, True.intro⟩, step177425⟩, True.intro⟩, step177426⟩, True.intro⟩, step177427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58112 : Forces 13 101 10 [1,5,0,4,0,2,0,9,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step110414
  decide +kernel

theorem step58113 : Forces 13 101 10 [1,5,0,4,0,2,0,0,9,8,7,3] [] Required := by
  refine priced 10000 [(645,p 0x5d320e61e394824418820c2),(968,p 0x55120e61e314824418820c2),(322,p 0x99e39cc34629018c6)] ?_
  decide +kernel

theorem step26660 : Forces 13 101 9 [1,5,0,4,0,2,0,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step58108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58109⟩, True.intro⟩, step58110⟩, True.intro⟩, step58111⟩, step58112⟩, step58113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12101 : Forces 13 101 8 [1,5,0,4,0,2,0,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step26654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26655⟩, True.intro⟩, step26656⟩, True.intro⟩, step26657⟩, step26658⟩, step26659⟩, step26660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5272 : Forces 13 101 7 [1,5,0,4,0,2,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step12094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12095⟩, True.intro⟩, step12096⟩, True.intro⟩, step12097⟩, step12098⟩, step12099⟩, step12100⟩, step12101⟩, True.intro⟩
  decide +kernel

theorem step1971 : Forces 13 101 6 [1,5,0,4,0,2,0,0,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step5272
  decide +kernel

theorem step1972 : Forces 13 101 6 [1,0,5,4,0,2,0,0,0,0,0,3] [] Required := by
  refine priced 10002 [(833,p 0x196595d324e61e314818a3122082),(417,p 0x196554d120e61e314818a3122082),(417,p 0xcb2aa6890730d14a4122082)] ?_
  decide +kernel

theorem step1973 : Forces 13 101 6 [1,0,0,4,5,2,0,0,0,0,0,3] [] Required := by
  refine priced 9999 [(329,p 0x1965965520e61072883906962882),(66,p 0x1965965320e61072883905962882),(263,p 0x1965965320e61072873905962882),(66,p 0x1965955320e61072873905962882),(197,p 0x1965955320e60e72873905962882),(197,p 0x196594d320e60e72873905922082),(724,p 0x6554d11ce70a1082)] ?_
  decide +kernel

theorem step1974 : Forces 13 101 6 [1,0,0,4,0,2,5,0,0,0,0,3] [] Required := by
  refine priced 10001 [(143,p 0x1965964c41c620c44829079a3082),(500,p 0x1965954941c4a0c3c72904922082),(143,p 0x196594c941c420c3c72904922082),(285,p 0x196574c941c420c3c72904922082),(143,p 0x196574c841c420c3c72904922082),(286,p 0x196554c841c420c3c62904922082),(214,p 0x32529421080a1082)] ?_
  decide +kernel

theorem step5273 : Forces 13 101 7 [1,0,0,4,0,2,0,5,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc4472905962882),(1,p 0x1965925282641cc3c62904922082),(1,p 0x1965325282239cc34529038e1882)] ?_
  decide +kernel

theorem step5274 : Forces 13 101 7 [1,6,0,4,0,2,0,5,0,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2c98941528e622414834518828c2),(1,p 0xcb2a94941120e61a314824418820c2),(4,p 0x5ad6)] ?_
  decide +kernel

theorem step5275 : Forces 13 101 7 [1,0,6,4,0,2,0,5,0,0,0,3] [] Required := by
  refine priced 10000 [(70,p 0xcb2c98941930e622414820a31a3082),(423,p 0xcb2c98941524e61e314818a3122082),(422,p 0xcb2a92941324e61a314818a3122082),(282,p 0xcb2a92941120e61a314818a3122082),(423,p 0x6595494a0890730d18a4122082),(211,p 0x2e5294)] ?_
  decide +kernel

theorem step5276 : Forces 13 101 7 [1,0,0,4,6,2,0,5,0,0,0,3] [] Required := by
  refine priced 10002 [(161,p 0xcb2c98941930e618728b3908a24082),(592,p 0xcb2c98941320e610728839069a3082),(725,p 0x192d4a0a1082)] ?_
  decide +kernel

theorem step5277 : Forces 13 101 7 [1,0,0,4,0,2,6,5,0,0,0,3] [] Required := by
  refine priced 10002 [(358,p 0xcb2c98940c49c624c54929089e3882),(144,p 0xcb2c98940c49c5a4c4482906922082),(520,p 0xcb299294062944922082),(349,p 0x192d4a0a1082)] ?_
  decide +kernel

theorem step5278 : Forces 13 101 7 [1,0,0,4,0,2,0,5,6,0,0,3] [] Required := by
  refine priced 10003 [(769,p 0xcb2629231482a49cc4472906962882),(193,p 0xcb2629231482649cc3462904922082),(192,p 0x65729492649cc3462904922082),(769,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5279 : Forces 13 101 7 [1,0,0,4,0,2,0,5,0,6,0,3] [] Required := by
  refine priced 16 [(1,p 0xc98b51931282a51cc4482906962882),(1,p 0xc98b51529282241cc3462904922082),(1,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step12102 : Forces 13 101 8 [1,0,0,4,0,2,0,5,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step110415 : Forces 13 101 11 [1,7,0,4,0,2,0,5,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110416 : Forces 13 101 11 [1,7,10,4,0,2,0,5,0,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step110417 : Forces 13 101 11 [1,7,0,4,10,2,0,5,0,0,6,3] [] Required := by
  refine priced 9998 [(556,p 0x1964c4a0a94730939441c834618830c2),(277,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step177428 : Forces 13 101 12 [1,7,0,4,0,2,10,5,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step177429 : Forces 13 101 12 [1,7,11,4,0,2,10,5,0,0,6,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step177430 : Forces 13 101 12 [1,7,0,4,11,2,10,5,0,0,6,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step177431 : Forces 13 101 12 [1,7,0,4,0,2,10,5,11,0,6,3] [] Required := by
  refine priced 10002 [(139,p 0xc98a48c520528e294626414834618830c2),(972,p 0x326292294822314824418820c2),(417,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step177432 : Forces 13 101 12 [1,7,0,4,0,2,10,5,0,11,6,3] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step110418 : Forces 13 101 11 [1,7,0,4,0,2,10,5,0,0,6,3] [] Required := by
  refine splitGap ?_ step177428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177429⟩, True.intro⟩, step177430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177431⟩, step177432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110419 : Forces 13 101 11 [1,7,0,4,0,2,0,5,10,0,6,3] [] Required := by
  refine priced 9999 [(222,p 0x19314918a41524e622414834618830c2),(445,p 0x19314918a41324e622394834418820c2),(222,p 0x19314916a41324e61e314834418820c2),(333,p 0x192d4914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step177433 : Forces 13 101 12 [1,7,0,4,0,2,0,5,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177434 : Forces 13 101 12 [1,7,11,4,0,2,0,5,0,10,6,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step177435 : Forces 13 101 12 [1,7,0,4,11,2,0,5,0,10,6,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step177436 : Forces 13 101 12 [1,7,0,4,0,2,11,5,0,10,6,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step177437 : Forces 13 101 12 [1,7,0,4,0,2,0,5,11,10,6,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step110420 : Forces 13 101 11 [1,7,0,4,0,2,0,5,0,10,6,3] [] Required := by
  refine splitGap ?_ step177433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177434⟩, True.intro⟩, step177435⟩, True.intro⟩, step177436⟩, True.intro⟩, step177437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58114 : Forces 13 101 10 [1,7,0,4,0,2,0,5,0,0,6,3] [] Required := by
  refine splitGap ?_ step110415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110416⟩, True.intro⟩, step110417⟩, True.intro⟩, step110418⟩, True.intro⟩, step110419⟩, step110420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26661 : Forces 13 101 9 [1,7,0,4,0,2,0,5,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58114
  decide +kernel

theorem step12103 : Forces 13 101 8 [1,7,0,4,0,2,0,5,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step26661
  decide +kernel

theorem step12104 : Forces 13 101 8 [1,0,7,4,0,2,0,5,0,0,6,3] [] Required := by
  refine priced 10002 [(122,p 0x32c98941930e626414820a31a3082),(488,p 0x32c98941324e61e314818a3122082),(122,p 0x32b94941324e61e314818a3122082),(488,p 0x32a92941120e61a314818a3122082),(365,p 0x65325282241cc18a5122082)] ?_
  decide +kernel

theorem step12105 : Forces 13 101 8 [1,0,0,4,7,2,0,5,0,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step12106 : Forces 13 101 8 [1,0,0,4,0,2,7,5,0,0,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step12107 : Forces 13 101 8 [1,0,0,4,0,2,0,5,7,0,6,3] [] Required := by
  refine priced 10004 [(117,p 0x32629231483261cc4c929089e3882),(13,p 0x32629231483261cc4482906962882),(325,p 0x32629231482a49cc4482906962882),(13,p 0x32629231482a49cc4482906922082),(571,p 0x3262922d482649cc3462906922082),(13,p 0x3262922d482649cc3462904922082)] ?_
  decide +kernel

theorem step26662 : Forces 13 101 9 [1,0,0,4,0,2,0,5,0,7,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step26663 : Forces 13 101 9 [1,8,0,4,0,2,0,5,0,7,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step26664 : Forces 13 101 9 [1,0,8,4,0,2,0,5,0,7,6,3] [] Required := by
  refine priced 10002 [(66,p 0xc98941930e626414820a31a3082),(33,p 0xc98941324e62241481ca31a3082),(792,p 0xc96941324e61e314818a3122082),(710,p 0x4c94a0890730d18a4122082)] ?_
  decide +kernel

theorem step26665 : Forces 13 101 9 [1,0,0,4,8,2,0,5,0,7,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98941324e61072883906922082),(2,p 0x38a1082)] ?_
  decide +kernel

theorem step26666 : Forces 13 101 9 [1,0,0,4,0,2,8,5,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step26667 : Forces 13 101 9 [1,0,0,4,0,2,0,5,8,7,6,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step12108 : Forces 13 101 8 [1,0,0,4,0,2,0,5,0,7,6,3] [] Required := by
  refine splitGap ?_ step26662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26663⟩, step26664⟩, True.intro⟩, step26665⟩, True.intro⟩, step26666⟩, True.intro⟩, step26667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5280 : Forces 13 101 7 [1,0,0,4,0,2,0,5,0,0,6,3] [] Required := by
  refine splitGap ?_ step12102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12103⟩, step12104⟩, True.intro⟩, step12105⟩, True.intro⟩, step12106⟩, True.intro⟩, step12107⟩, step12108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1975 : Forces 13 101 6 [1,0,0,4,0,2,0,5,0,0,0,3] [] Required := by
  refine splitGap ?_ step5273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5274⟩, step5275⟩, True.intro⟩, step5276⟩, True.intro⟩, step5277⟩, True.intro⟩, step5278⟩, step5279⟩, step5280⟩, True.intro⟩
  decide +kernel

theorem step1976 : Forces 13 101 6 [1,0,0,4,0,2,0,0,5,0,0,3] [] Required := by
  refine priced 10001 [(417,p 0x1964c524ca649cc3c72906962082),(416,p 0x1964c524ba649cc3c72906922082),(417,p 0x1964c524aa649cc3c72905922082),(1042,p 0x2d6b0a1082)] ?_
  decide +kernel

end Pure13L101
