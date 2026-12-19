import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26568 : Forces 13 101 9 [1,4,0,7,0,2,0,0,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step26569 : Forces 13 101 9 [1,4,8,7,0,2,0,0,0,6,0,3] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb2b96731320a40e51862883142),(128,p 0x64c5a8cb2b96731120a40c51862883142),(45,p 0x64c5a8cb2a9473111ca40c51862883142),(21,p 0x19316a32ca241cc4472903146),(12,p 0xc98b51965120e6223148),(145,p 0xc98b51965120e61e3148),(160,p 0xc98b51955120e61e3148),(780,p 0xc98b51755120e61e3148),(20,p 0xc98b5174d120e61e3148),(140,p 0xc98b51745120e61e3148),(66,p 0x3262d44d1448398314a),(140,p 0x3262d44d13c7398314a)] ?_
  decide +kernel

theorem step26570 : Forces 13 101 9 [1,4,0,7,8,2,0,0,0,6,0,3] [] Required := by
  refine priced 10006 [(79,p 0x64c5a8cb2c96730a39449c83c718838c2),(735,p 0x64c5a8cb2992730839439c834618830c2),(866,p 0x192d6a2689e39cc),(289,p 0x316b264210),(78,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step57985 : Forces 13 101 10 [1,4,0,7,0,2,8,0,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step57986 : Forces 13 101 10 [1,4,9,7,0,2,8,0,0,6,0,3] [] Required := by
  refine priced 10000 [(210,p 0x3262d465729071483111ca40e51862883142),(567,p 0x64c5a8caa4a0e25061e3148),(336,p 0x64c5a8ba6420e21061e3148),(736,p 0x19316a2a8908388418394a),(168,p 0x325ad4548420314a)] ?_
  decide +kernel

theorem step57987 : Forces 13 101 10 [1,4,0,7,9,2,8,0,0,6,0,3] [] Required := by
  refine priced 10002 [(833,p 0x19316a32a928389418420a24418820c2),(834,p 0xc98b5174c841c420c24418820c2)] ?_
  decide +kernel

theorem step57988 : Forces 13 101 10 [1,4,0,7,0,2,8,9,0,6,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d464a4a04a4e252622394824418820c2),(167,p 0x3262d464a4a04a4e25261e314824418820c2),(667,p 0xc98b51525281e314824418820c2),(1333,p 0x5ad6)] ?_
  decide +kernel

theorem step57989 : Forces 13 101 10 [1,4,0,7,0,2,8,0,9,6,0,3] [] Required := by
  refine priced 10002 [(1111,p 0x3262d431692a4a0e25061e394824418820c2),(556,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step177134 : Forces 13 101 12 [1,4,0,7,0,2,8,0,0,6,9,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step177135 : Forces 13 101 12 [1,4,11,7,0,2,8,0,0,6,9,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step177136 : Forces 13 101 12 [1,4,0,7,11,2,8,0,0,6,9,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step354986 : Forces 13 101 14 [1,4,0,7,0,2,8,11,0,6,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step354987 : Forces 13 101 14 [1,4,13,7,0,2,8,11,0,6,9,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step354988 : Forces 13 101 14 [1,4,0,7,13,2,8,11,0,6,9,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step354989 : Forces 13 101 14 [1,4,0,7,0,2,8,11,13,6,9,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step265066 : Forces 13 101 13 [1,4,0,7,0,2,8,11,0,6,9,3] [] Required := by
  refine splitGap ?_ step354986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354987⟩, True.intro⟩, step354988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177137 : Forces 13 101 12 [1,4,0,7,0,2,8,11,0,6,9,3] [] Required := by
  refine advance 10 12 ?_ step265066
  decide +kernel

theorem step177138 : Forces 13 101 12 [1,4,0,7,0,2,8,0,11,6,9,3] [] Required := by
  refine priced 10002 [(667,p 0x2a4a0e250622394824418820c2),(333,p 0x264a0e21061e394824418820c2),(333,p 0x264a0e21061e314824418820c2),(334,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step110220 : Forces 13 101 11 [1,4,0,7,0,2,8,0,0,6,9,3] [] Required := by
  refine splitGap ?_ step177134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177135⟩, True.intro⟩, step177136⟩, True.intro⟩, True.intro⟩, step177137⟩, step177138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57990 : Forces 13 101 10 [1,4,0,7,0,2,8,0,0,6,9,3] [] Required := by
  refine advance 5 7 ?_ step110220
  decide +kernel

theorem step26571 : Forces 13 101 9 [1,4,0,7,0,2,8,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step57985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57986⟩, True.intro⟩, step57987⟩, True.intro⟩, True.intro⟩, step57988⟩, step57989⟩, True.intro⟩, step57990⟩, True.intro⟩
  decide +kernel

theorem step57991 : Forces 13 101 10 [1,4,0,7,0,2,0,8,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57992 : Forces 13 101 10 [1,4,9,7,0,2,0,8,0,6,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step57993 : Forces 13 101 10 [1,4,0,7,9,2,0,8,0,6,0,3] [] Required := by
  refine priced 10001 [(149,p 0x3262d464c4a0c98730b39451c83c618830c2),(672,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step110221 : Forces 13 101 11 [1,4,0,7,0,2,9,8,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step110222 : Forces 13 101 11 [1,4,10,7,0,2,9,8,0,6,0,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step110223 : Forces 13 101 11 [1,4,0,7,10,2,9,8,0,6,0,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step110224 : Forces 13 101 11 [1,4,0,7,0,2,9,8,10,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step110225 : Forces 13 101 11 [1,4,0,7,0,2,9,8,0,6,10,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step57994 : Forces 13 101 10 [1,4,0,7,0,2,9,8,0,6,0,3] [] Required := by
  refine splitGap ?_ step110221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110222⟩, True.intro⟩, step110223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110224⟩, True.intro⟩, step110225⟩, True.intro⟩
  decide +kernel

theorem step57995 : Forces 13 101 10 [1,4,0,7,0,2,0,8,9,6,0,3] [] Required := by
  refine priced 10002 [(179,p 0x3262d4316918b41528e622414834618830c2),(178,p 0x3262d4316918b41524e622394834618830c2),(179,p 0x3262d4316918b41524e622394834418820c2),(714,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step110226 : Forces 13 101 11 [1,4,0,7,0,2,0,8,0,6,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110227 : Forces 13 101 11 [1,4,10,7,0,2,0,8,0,6,9,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step110228 : Forces 13 101 11 [1,4,0,7,10,2,0,8,0,6,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110229 : Forces 13 101 11 [1,4,0,7,0,2,10,8,0,6,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110230 : Forces 13 101 11 [1,4,0,7,0,2,0,8,10,6,9,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step57996 : Forces 13 101 10 [1,4,0,7,0,2,0,8,0,6,9,3] [] Required := by
  refine splitGap ?_ step110226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110227⟩, True.intro⟩, step110228⟩, True.intro⟩, step110229⟩, True.intro⟩, step110230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26572 : Forces 13 101 9 [1,4,0,7,0,2,0,8,0,6,0,3] [] Required := by
  refine splitGap ?_ step57991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57992⟩, True.intro⟩, step57993⟩, True.intro⟩, step57994⟩, True.intro⟩, step57995⟩, True.intro⟩, step57996⟩, True.intro⟩
  decide +kernel

theorem step26573 : Forces 13 101 9 [1,4,0,7,0,2,0,0,8,6,0,3] [] Required := by
  refine priced 10002 [(109,p 0x64c5a862d265930e626414834618830c2),(108,p 0x64c5a862d265528e626414834618830c2),(218,p 0x64c5a862d255120e61e394824418820c2),(869,p 0x64c5a862d255120e61e314824418820c2),(218,p 0x64c5a862d255120e61e314824318818c2)] ?_
  decide +kernel

theorem step57997 : Forces 13 101 10 [1,4,0,7,0,2,0,0,0,6,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57998 : Forces 13 101 10 [1,4,9,7,0,2,0,0,0,6,8,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step57999 : Forces 13 101 10 [1,4,0,7,9,2,0,0,0,6,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step58000 : Forces 13 101 10 [1,4,0,7,0,2,9,0,0,6,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step110231 : Forces 13 101 11 [1,4,0,7,0,2,0,9,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110232 : Forces 13 101 11 [1,4,10,7,0,2,0,9,0,6,8,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step110233 : Forces 13 101 11 [1,4,0,7,10,2,0,9,0,6,8,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step354990 : Forces 13 101 14 [1,4,0,7,0,2,10,9,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step354991 : Forces 13 101 14 [1,4,13,7,0,2,10,9,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step444940 : Forces 13 101 17 [1,4,0,7,13,2,10,9,0,6,8,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444941 : Forces 13 101 17 [1,4,16,7,13,2,10,9,0,6,8,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step444942 : Forces 13 101 17 [1,4,0,7,13,2,10,9,16,6,8,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step433367 : Forces 13 101 16 [1,4,0,7,13,2,10,9,0,6,8,3] [] Required := by
  refine splitGap ?_ step444940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406852 : Forces 13 101 15 [1,4,0,7,13,2,10,9,0,6,8,3] [] Required := by
  refine advance 4 6 ?_ step433367
  decide +kernel

theorem step354992 : Forces 13 101 14 [1,4,0,7,13,2,10,9,0,6,8,3] [] Required := by
  refine advance 9 11 ?_ step406852
  decide +kernel

theorem step354993 : Forces 13 101 14 [1,4,0,7,0,2,10,9,13,6,8,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step265067 : Forces 13 101 13 [1,4,0,7,0,2,10,9,0,6,8,3] [] Required := by
  refine splitGap ?_ step354990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354991⟩, True.intro⟩, step354992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177139 : Forces 13 101 12 [1,4,0,7,0,2,10,9,0,6,8,3] [] Required := by
  refine advance 5 7 ?_ step265067
  decide +kernel

theorem step110234 : Forces 13 101 11 [1,4,0,7,0,2,10,9,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step177139
  decide +kernel

theorem step110235 : Forces 13 101 11 [1,4,0,7,0,2,0,9,10,6,8,3] [] Required := by
  refine priced 10003 [(556,p 0x1324e61e394824418820c2),(1111,p 0x1120e61e314824418820c2),(1111,p 0x294a)] ?_
  decide +kernel

theorem step58001 : Forces 13 101 10 [1,4,0,7,0,2,0,9,0,6,8,3] [] Required := by
  refine splitGap ?_ step110231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110232⟩, True.intro⟩, step110233⟩, True.intro⟩, step110234⟩, True.intro⟩, step110235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58002 : Forces 13 101 10 [1,4,0,7,0,2,0,0,9,6,8,3] [] Required := by
  refine priced 10005 [(152,p 0x6572ce626414834618830c2),(151,p 0x5d324e622394824418820c2),(1212,p 0x55120e61e314824418820c2),(152,p 0x44f1ce61a3148)] ?_
  decide +kernel

theorem step26574 : Forces 13 101 9 [1,4,0,7,0,2,0,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step57997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57998⟩, True.intro⟩, step57999⟩, True.intro⟩, step58000⟩, step58001⟩, step58002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12052 : Forces 13 101 8 [1,4,0,7,0,2,0,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step26568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26569⟩, True.intro⟩, step26570⟩, True.intro⟩, step26571⟩, step26572⟩, step26573⟩, True.intro⟩, step26574⟩, True.intro⟩
  decide +kernel

theorem step26575 : Forces 13 101 9 [1,4,0,0,7,2,0,0,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step26576 : Forces 13 101 9 [1,4,8,0,7,2,0,0,0,6,0,3] [] Required := by
  refine priced 10000 [(508,p 0x64c5a8cb2a94730939478c41862083102),(170,p 0x64c5a8cae992730839478c41862083102),(339,p 0x3262d45533c73982108),(847,p 0x3262d44d13c73982108)] ?_
  decide +kernel

theorem step26577 : Forces 13 101 9 [1,4,0,8,7,2,0,0,0,6,0,3] [] Required := by
  refine priced 10006 [(79,p 0x64c5a8cb2c96730a39449c83c718838c2),(735,p 0x64c5a8cb2992730839439c834618830c2),(866,p 0x192d6a2689e39cc),(289,p 0x316b264210),(78,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step26578 : Forces 13 101 9 [1,4,0,0,7,2,8,0,0,6,0,3] [] Required := by
  refine priced 9998 [(376,p 0x64c5a8cb2620e29061482913c718838c2),(215,p 0x64c5a8caa4a0e210610828d1c318818c2),(189,p 0x19316a2a990838d1c318818c2),(295,p 0x19316a2a890838d1c318818c2),(188,p 0x19316a2a890838b1c318818c2),(377,p 0x64c5a8a90840b1c318818c2),(188,p 0x64c5a8990840b1c318818c2)] ?_
  decide +kernel

theorem step110236 : Forces 13 101 11 [1,4,0,0,7,2,0,8,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step110237 : Forces 13 101 11 [1,4,10,0,7,2,0,8,0,6,0,3] [] Required := by
  refine priced 84 [(1,p 0x3262d464c4a0a94730939488e41862083102),(5,p 0x3262d464c4a0a94730939478c41862083102),(2,p 0x3262d45494a089073073942908)] ?_
  decide +kernel

theorem step110238 : Forces 13 101 11 [1,4,0,10,7,2,0,8,0,6,0,3] [] Required := by
  refine priced 14 [(1,p 0x3262d464c4a0a94730939441c83c618830c2)] ?_
  decide +kernel

theorem step110239 : Forces 13 101 11 [1,4,0,0,7,2,10,8,0,6,0,3] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e292614929134618830c2),(769,p 0x64c5a8a92940d24318818c2),(769,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step110240 : Forces 13 101 11 [1,4,0,0,7,2,0,8,10,6,0,3] [] Required := by
  refine priced 9999 [(645,p 0x3262d4316918b41528e612728f34618830c2),(323,p 0x19316a18b49120e60e728d24318818c2),(322,p 0x64c5a878e73091c318818c2)] ?_
  decide +kernel

theorem step177140 : Forces 13 101 12 [1,4,0,0,7,2,0,8,0,6,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step177141 : Forces 13 101 12 [1,4,11,0,7,2,0,8,0,6,10,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177142 : Forces 13 101 12 [1,4,0,11,7,2,0,8,0,6,10,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step177143 : Forces 13 101 12 [1,4,0,0,7,2,11,8,0,6,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step177144 : Forces 13 101 12 [1,4,0,0,7,2,0,8,11,6,10,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step110241 : Forces 13 101 11 [1,4,0,0,7,2,0,8,0,6,10,3] [] Required := by
  refine splitGap ?_ step177140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177141⟩, step177142⟩, True.intro⟩, True.intro⟩, step177143⟩, True.intro⟩, step177144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58003 : Forces 13 101 10 [1,4,0,0,7,2,0,8,0,6,0,3] [] Required := by
  refine splitGap ?_ step110236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110237⟩, step110238⟩, True.intro⟩, True.intro⟩, step110239⟩, True.intro⟩, step110240⟩, True.intro⟩, step110241⟩, True.intro⟩
  decide +kernel

theorem step26579 : Forces 13 101 9 [1,4,0,0,7,2,0,8,0,6,0,3] [] Required := by
  refine advance 4 6 ?_ step58003
  decide +kernel

theorem step26580 : Forces 13 101 9 [1,4,0,0,7,2,0,0,8,6,0,3] [] Required := by
  refine priced 9997 [(65,p 0x64c5a862d265528e614728f3c618830c2),(519,p 0x64c5a862d265524e612728f34618830c2),(390,p 0x64c5a862d25511ce60e728d1c318818c2),(65,p 0x64c5a862d25511ce60e728b1c318818c2),(519,p 0x64c5a85ad24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step110242 : Forces 13 101 11 [1,4,0,0,7,2,0,0,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step110243 : Forces 13 101 11 [1,4,10,0,7,2,0,0,0,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step110244 : Forces 13 101 11 [1,4,0,10,7,2,0,0,0,6,8,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step110245 : Forces 13 101 11 [1,4,0,0,7,2,10,0,0,6,8,3] [] Required := by
  refine priced 8 [(1,p 0x2e990838b1c318818c2),(1,p 0x2a890838b1c318818c2),(1,p 0x4d121071618c6),(1,p 0x1321081618c6)] ?_
  decide +kernel

theorem step265068 : Forces 13 101 13 [1,4,0,0,7,2,0,10,0,6,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step265069 : Forces 13 101 13 [1,4,12,0,7,2,0,10,0,6,8,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step354994 : Forces 13 101 14 [1,4,0,12,7,2,0,10,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step354995 : Forces 13 101 14 [1,4,13,12,7,2,0,10,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step354996 : Forces 13 101 14 [1,4,0,12,7,2,13,10,0,6,8,3] [] Required := by
  refine priced 3 [(1,p 0x52521c318818c2)] ?_
  decide +kernel

theorem step354997 : Forces 13 101 14 [1,4,0,12,7,2,0,10,13,6,8,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step265070 : Forces 13 101 13 [1,4,0,12,7,2,0,10,0,6,8,3] [] Required := by
  refine splitGap ?_ step354994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354996⟩, True.intro⟩, step354997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265071 : Forces 13 101 13 [1,4,0,0,7,2,12,10,0,6,8,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step265072 : Forces 13 101 13 [1,4,0,0,7,2,0,10,12,6,8,3] [] Required := by
  refine priced 10001 [(1429,p 0x1120e60e728d24318818c2),(1428,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step177145 : Forces 13 101 12 [1,4,0,0,7,2,0,10,0,6,8,3] [] Required := by
  refine splitGap ?_ step265068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265069⟩, step265070⟩, True.intro⟩, True.intro⟩, step265071⟩, True.intro⟩, step265072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110246 : Forces 13 101 11 [1,4,0,0,7,2,0,10,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step177145
  decide +kernel

theorem step110247 : Forces 13 101 11 [1,4,0,0,7,2,0,0,10,6,8,3] [] Required := by
  refine priced 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step58004 : Forces 13 101 10 [1,4,0,0,7,2,0,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step110242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110243⟩, step110244⟩, True.intro⟩, True.intro⟩, step110245⟩, step110246⟩, step110247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26581 : Forces 13 101 9 [1,4,0,0,7,2,0,0,0,6,8,3] [] Required := by
  refine advance 4 6 ?_ step58004
  decide +kernel

theorem step12053 : Forces 13 101 8 [1,4,0,0,7,2,0,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step26575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26576⟩, step26577⟩, True.intro⟩, True.intro⟩, step26578⟩, step26579⟩, step26580⟩, True.intro⟩, step26581⟩, True.intro⟩
  decide +kernel

theorem step26582 : Forces 13 101 9 [1,4,0,0,0,2,7,0,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step26583 : Forces 13 101 9 [1,4,8,0,0,2,7,0,0,6,0,3] [] Required := by
  refine priced 9998 [(193,p 0x64c5a8cb2520e29062678e41862083102),(801,p 0x64c5a8caa420e21061e68841842082102),(180,p 0x64c5a8aa6420e21061e68841842082102),(677,p 0x19316a2a99083884187922106),(55,p 0xc98b51521081e2108)] ?_
  decide +kernel

theorem step110248 : Forces 13 101 11 [1,4,0,8,0,2,7,0,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step110249 : Forces 13 101 11 [1,4,10,8,0,2,7,0,0,6,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8ca64a0e21061e3148),(1,p 0x64c5a8aa6420e21061e3148)] ?_
  decide +kernel

theorem step110250 : Forces 13 101 11 [1,4,0,8,10,2,7,0,0,6,0,3] [] Required := by
  refine priced 4998 [(86,p 0x3262d4659310718830a4144a0844718838c2),(431,p 0xc98b5194c941c420c24418820c2),(259,p 0xc98b5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step110251 : Forces 13 101 11 [1,4,0,8,0,2,7,10,0,6,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d464a4a04a4e252622394824418820c2),(278,p 0x19316a324a5025271e314824418820c2),(556,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step110252 : Forces 13 101 11 [1,4,0,8,0,2,7,0,10,6,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a4a0e25061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step177146 : Forces 13 101 12 [1,4,0,8,0,2,7,0,0,6,10,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step177147 : Forces 13 101 12 [1,4,11,8,0,2,7,0,0,6,10,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step177148 : Forces 13 101 12 [1,4,0,8,11,2,7,0,0,6,10,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step177149 : Forces 13 101 12 [1,4,0,8,0,2,7,11,0,6,10,3] [] Required := by
  refine priced 10002 [(667,p 0x64a4a04a4e252622394824418820c2),(333,p 0x64a4a04a4e25261e394824418820c2),(667,p 0x1525281e314824418820c2)] ?_
  decide +kernel

theorem step177150 : Forces 13 101 12 [1,4,0,8,0,2,7,0,11,6,10,3] [] Required := by
  refine priced 10002 [(667,p 0x2a4a0e250622394824418820c2),(333,p 0x264a0e21061e394824418820c2),(333,p 0x264a0e21061e314824418820c2),(334,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step110253 : Forces 13 101 11 [1,4,0,8,0,2,7,0,0,6,10,3] [] Required := by
  refine splitGap ?_ step177146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177147⟩, True.intro⟩, step177148⟩, True.intro⟩, True.intro⟩, step177149⟩, step177150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58005 : Forces 13 101 10 [1,4,0,8,0,2,7,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step110248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110249⟩, True.intro⟩, step110250⟩, True.intro⟩, True.intro⟩, step110251⟩, step110252⟩, True.intro⟩, step110253⟩, True.intro⟩
  decide +kernel

theorem step26584 : Forces 13 101 9 [1,4,0,8,0,2,7,0,0,6,0,3] [] Required := by
  refine advance 5 7 ?_ step58005
  decide +kernel

theorem step26585 : Forces 13 101 9 [1,4,0,0,8,2,7,0,0,6,0,3] [] Required := by
  refine priced 9998 [(376,p 0x64c5a8cb2620e29061482913c718838c2),(215,p 0x64c5a8caa4a0e210610828d1c318818c2),(189,p 0x19316a2a990838d1c318818c2),(295,p 0x19316a2a890838d1c318818c2),(188,p 0x19316a2a890838b1c318818c2),(377,p 0x64c5a8a90840b1c318818c2),(188,p 0x64c5a8990840b1c318818c2)] ?_
  decide +kernel

theorem step26586 : Forces 13 101 9 [1,4,0,0,0,2,7,8,0,6,0,3] [] Required := by
  refine priced 10002 [(41,p 0x64c5a8c98940a49c524c44f24418820c2),(1143,p 0x64c5a8b94940949c4a4c44f24418820c2),(326,p 0x19316a2a4a5034924318818c2),(531,p 0x64c5a84a523491c318818c2),(530,p 0xb5ac2108)] ?_
  decide +kernel

theorem step26587 : Forces 13 101 9 [1,4,0,0,0,2,7,0,8,6,0,3] [] Required := by
  refine priced 10000 [(96,p 0x64c5a862d264c41c620c5513c718838c2),(962,p 0x64c5a862d254941c4a0c3cf24418820c2),(192,p 0x64c5a862d24c941c420c3cd24418820c2),(481,p 0x64c5a842103c91c318818c2)] ?_
  decide +kernel

theorem step110254 : Forces 13 101 11 [1,4,0,0,0,2,7,0,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step110255 : Forces 13 101 11 [1,4,10,0,0,2,7,0,0,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step265073 : Forces 13 101 13 [1,4,0,10,0,2,7,0,0,6,8,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step265074 : Forces 13 101 13 [1,4,12,10,0,2,7,0,0,6,8,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step265075 : Forces 13 101 13 [1,4,0,10,12,2,7,0,0,6,8,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step354998 : Forces 13 101 14 [1,4,0,10,0,2,7,12,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step354999 : Forces 13 101 14 [1,4,13,10,0,2,7,12,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step355000 : Forces 13 101 14 [1,4,0,10,13,2,7,12,0,6,8,3] [] Required := by
  refine priced 3 [(1,p 0x52521c318818c2)] ?_
  decide +kernel

theorem step355001 : Forces 13 101 14 [1,4,0,10,0,2,7,12,13,6,8,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step265076 : Forces 13 101 13 [1,4,0,10,0,2,7,12,0,6,8,3] [] Required := by
  refine splitGap ?_ step354998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354999⟩, True.intro⟩, step355000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265077 : Forces 13 101 13 [1,4,0,10,0,2,7,0,12,6,8,3] [] Required := by
  refine priced 10002 [(1111,p 0x2a4a0e25061e394824418820c2),(556,p 0x26420e21061e394824418820c2)] ?_
  decide +kernel

theorem step177151 : Forces 13 101 12 [1,4,0,10,0,2,7,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step265073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265074⟩, True.intro⟩, step265075⟩, True.intro⟩, True.intro⟩, step265076⟩, step265077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110256 : Forces 13 101 11 [1,4,0,10,0,2,7,0,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step177151
  decide +kernel

theorem step110257 : Forces 13 101 11 [1,4,0,0,10,2,7,0,0,6,8,3] [] Required := by
  refine priced 8 [(1,p 0x2e990838b1c318818c2),(1,p 0x2a890838b1c318818c2),(1,p 0x4d121071618c6),(1,p 0x1321081618c6)] ?_
  decide +kernel

theorem step110258 : Forces 13 101 11 [1,4,0,0,0,2,7,10,0,6,8,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step110259 : Forces 13 101 11 [1,4,0,0,0,2,7,0,10,6,8,3] [] Required := by
  refine priced 9999 [(1333,p 0x54941c4a0c3cf24418820c2),(667,p 0x42103c91c318818c2)] ?_
  decide +kernel

theorem step58006 : Forces 13 101 10 [1,4,0,0,0,2,7,0,0,6,8,3] [] Required := by
  refine splitGap ?_ step110254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110255⟩, step110256⟩, step110257⟩, True.intro⟩, True.intro⟩, step110258⟩, step110259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26588 : Forces 13 101 9 [1,4,0,0,0,2,7,0,0,6,8,3] [] Required := by
  refine advance 5 7 ?_ step58006
  decide +kernel

theorem step12054 : Forces 13 101 8 [1,4,0,0,0,2,7,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step26582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26583⟩, step26584⟩, step26585⟩, True.intro⟩, True.intro⟩, step26586⟩, step26587⟩, True.intro⟩, step26588⟩, True.intro⟩
  decide +kernel

end Pure13L101
