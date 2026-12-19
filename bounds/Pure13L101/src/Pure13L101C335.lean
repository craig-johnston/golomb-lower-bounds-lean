import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26690 : Forces 13 101 9 [1,5,0,7,0,2,0,4,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step26691 : Forces 13 101 9 [1,5,8,7,0,2,0,4,0,0,0,3] [] Required := by
  refine priced 9999 [(370,p 0x65964c4a0992730f18a40c51862883142),(371,p 0xcb2a94941120e61a3148),(740,p 0xcb2a92941120e61a2948),(371,p 0x32baa4a50447398314a),(370,p 0x32aa64a50447398314a),(371,p 0x32aa64a503c7398314a)] ?_
  decide +kernel

theorem step26692 : Forces 13 101 9 [1,5,0,7,8,2,0,4,0,0,0,3] [] Required := by
  refine priced 9997 [(649,p 0x65964c4a0a94730939441c83c618830c2),(130,p 0x65964a4a0890730839439c834618830c2)] ?_
  decide +kernel

theorem step26693 : Forces 13 101 9 [1,5,0,7,0,2,8,4,0,0,0,3] [] Required := by
  refine priced 9996 [(256,p 0x65964c4a0624e31262649483c718838c2),(577,p 0x6595ca4a04a4e25261e314824418820c2),(449,p 0x1965525281e314824418820c2),(897,p 0x2e5294)] ?_
  decide +kernel

theorem step26694 : Forces 13 101 9 [1,5,0,7,0,2,0,4,8,0,0,3] [] Required := by
  refine priced 84 [(3,p 0x659314918a41528e622414834618830c2),(1,p 0x659314918a41324e622394834618830c2),(5,p 0x659314914a41324e61e314824418820c2),(1,p 0x659314914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step58147 : Forces 13 101 10 [1,5,0,7,0,2,0,4,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58148 : Forces 13 101 10 [1,5,9,7,0,2,0,4,0,8,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step58149 : Forces 13 101 10 [1,5,0,7,9,2,0,4,0,8,0,3] [] Required := by
  refine priced 5001 [(345,p 0x3262d464c4a0a94730939439c834618830c2),(172,p 0x19316a2a4a5044839839ca1c318818c2),(345,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step58150 : Forces 13 101 10 [1,5,0,7,0,2,9,4,0,8,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d464a4a04a4e252622394824418820c2),(167,p 0x3262d464a4a04a4e25261e314824418820c2),(667,p 0xc98b51525281e314824418820c2),(1333,p 0x5ad6)] ?_
  decide +kernel

theorem step58151 : Forces 13 101 10 [1,5,0,7,0,2,0,4,9,8,0,3] [] Required := by
  refine priced 10002 [(179,p 0x3262d4316918b41528e622414834618830c2),(178,p 0x3262d4316918b41524e622394834618830c2),(179,p 0x3262d4316918b41524e622394834418820c2),(714,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step110453 : Forces 13 101 11 [1,5,0,7,0,2,0,4,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110454 : Forces 13 101 11 [1,5,10,7,0,2,0,4,0,8,9,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step110455 : Forces 13 101 11 [1,5,0,7,10,2,0,4,0,8,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110456 : Forces 13 101 11 [1,5,0,7,0,2,10,4,0,8,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110457 : Forces 13 101 11 [1,5,0,7,0,2,0,4,10,8,9,3] [] Required := by
  refine priced 9999 [(222,p 0x1524e622414834618830c2),(445,p 0x1324e622394834418820c2),(222,p 0x1324e61e314834418820c2),(333,p 0x1324e61a314824418820c2)] ?_
  decide +kernel

theorem step58152 : Forces 13 101 10 [1,5,0,7,0,2,0,4,0,8,9,3] [] Required := by
  refine splitGap ?_ step110453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110454⟩, True.intro⟩, step110455⟩, True.intro⟩, step110456⟩, True.intro⟩, step110457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26695 : Forces 13 101 9 [1,5,0,7,0,2,0,4,0,8,0,3] [] Required := by
  refine splitGap ?_ step58147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58148⟩, True.intro⟩, step58149⟩, True.intro⟩, step58150⟩, True.intro⟩, step58151⟩, True.intro⟩, step58152⟩, True.intro⟩
  decide +kernel

theorem step58153 : Forces 13 101 10 [1,5,0,7,0,2,0,4,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58154 : Forces 13 101 10 [1,5,9,7,0,2,0,4,0,0,8,3] [] Required := by
  refine priced 10003 [(385,p 0x1964c4a099273111ca40c51862883142),(384,p 0x32b92941120e61a3148),(1154,p 0x32a92941120e61a2948)] ?_
  decide +kernel

theorem step58155 : Forces 13 101 10 [1,5,0,7,9,2,0,4,0,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step58156 : Forces 13 101 10 [1,5,0,7,0,2,9,4,0,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58157 : Forces 13 101 10 [1,5,0,7,0,2,0,4,9,0,8,3] [] Required := by
  refine priced 10003 [(556,p 0x19314918a41528e622394834618830c2),(555,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step110458 : Forces 13 101 11 [1,5,0,7,0,2,0,4,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110459 : Forces 13 101 11 [1,5,10,7,0,2,0,4,0,9,8,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step110460 : Forces 13 101 11 [1,5,0,7,10,2,0,4,0,9,8,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step355250 : Forces 13 101 14 [1,5,0,7,0,2,10,4,0,9,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step355251 : Forces 13 101 14 [1,5,13,7,0,2,10,4,0,9,8,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step355252 : Forces 13 101 14 [1,5,0,7,13,2,10,4,0,9,8,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step355253 : Forces 13 101 14 [1,5,0,7,0,2,10,4,13,9,8,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step265411 : Forces 13 101 13 [1,5,0,7,0,2,10,4,0,9,8,3] [] Required := by
  refine splitGap ?_ step355250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355251⟩, True.intro⟩, step355252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177491 : Forces 13 101 12 [1,5,0,7,0,2,10,4,0,9,8,3] [] Required := by
  refine advance 5 7 ?_ step265411
  decide +kernel

theorem step110461 : Forces 13 101 11 [1,5,0,7,0,2,10,4,0,9,8,3] [] Required := by
  refine advance 10 12 ?_ step177491
  decide +kernel

theorem step110462 : Forces 13 101 11 [1,5,0,7,0,2,0,4,10,9,8,3] [] Required := by
  refine priced 9999 [(222,p 0x1524e622414834618830c2),(445,p 0x1324e622394834418820c2),(222,p 0x1324e61e314834418820c2),(333,p 0x1324e61a314824418820c2)] ?_
  decide +kernel

theorem step58158 : Forces 13 101 10 [1,5,0,7,0,2,0,4,0,9,8,3] [] Required := by
  refine splitGap ?_ step110458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110459⟩, True.intro⟩, step110460⟩, True.intro⟩, step110461⟩, True.intro⟩, step110462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26696 : Forces 13 101 9 [1,5,0,7,0,2,0,4,0,0,8,3] [] Required := by
  refine splitGap ?_ step58153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58154⟩, True.intro⟩, step58155⟩, True.intro⟩, step58156⟩, True.intro⟩, step58157⟩, step58158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12140 : Forces 13 101 8 [1,5,0,7,0,2,0,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step26690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26691⟩, True.intro⟩, step26692⟩, True.intro⟩, step26693⟩, True.intro⟩, step26694⟩, step26695⟩, step26696⟩, True.intro⟩
  decide +kernel

theorem step12141 : Forces 13 101 8 [1,5,0,0,7,2,0,4,0,0,0,3] [] Required := by
  refine priced 10002 [(690,p 0xcb2c98941528e612728f34618830c2),(344,p 0xcb2a92941120e60e728d1c318818c2),(690,p 0x64a52818c6),(345,p 0x2e5294),(1379,p 0x5ad6)] ?_
  decide +kernel

theorem step12142 : Forces 13 101 8 [1,5,0,0,0,2,7,4,0,0,0,3] [] Required := by
  refine priced 9997 [(46,p 0xcb2c98940c49c624c4d344818840c2),(1019,p 0xcb2b94940949c4a4c44d24418820c2),(185,p 0x6595494a04a4e3cd24418820c2),(648,p 0x32ca64a5034b1c318818c2),(509,p 0x5ca5282108)] ?_
  decide +kernel

theorem step12143 : Forces 13 101 8 [1,5,0,0,0,2,0,4,7,0,0,3] [] Required := by
  refine priced 8 [(1,p 0xcb262922d482649cc44d34418820c2)] ?_
  decide +kernel

theorem step26697 : Forces 13 101 9 [1,5,0,0,0,2,0,4,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58159 : Forces 13 101 10 [1,5,8,0,0,2,0,4,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step58160 : Forces 13 101 10 [1,5,8,9,0,2,0,4,0,7,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step110463 : Forces 13 101 11 [1,5,8,0,9,2,0,4,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step110464 : Forces 13 101 11 [1,5,8,10,9,2,0,4,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step110465 : Forces 13 101 11 [1,5,8,0,9,2,10,4,0,7,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step110466 : Forces 13 101 11 [1,5,8,0,9,2,0,4,10,7,0,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step110467 : Forces 13 101 11 [1,5,8,0,9,2,0,4,0,7,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step58161 : Forces 13 101 10 [1,5,8,0,9,2,0,4,0,7,0,3] [] Required := by
  refine splitGap ?_ step110463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110464⟩, True.intro⟩, True.intro⟩, step110465⟩, True.intro⟩, step110466⟩, True.intro⟩, step110467⟩, True.intro⟩
  decide +kernel

theorem step58162 : Forces 13 101 10 [1,5,8,0,0,2,9,4,0,7,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step58163 : Forces 13 101 10 [1,5,8,0,0,2,0,4,9,7,0,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step110468 : Forces 13 101 11 [1,5,8,0,0,2,0,4,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step110469 : Forces 13 101 11 [1,5,8,10,0,2,0,4,0,7,9,3] [] Required := by
  refine priced 10000 [(714,p 0x1931282241cc4462903146),(1429,p 0xa92941120e61a2948)] ?_
  decide +kernel

theorem step110470 : Forces 13 101 11 [1,5,8,0,10,2,0,4,0,7,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110471 : Forces 13 101 11 [1,5,8,0,0,2,10,4,0,7,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110472 : Forces 13 101 11 [1,5,8,0,0,2,0,4,10,7,9,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step58164 : Forces 13 101 10 [1,5,8,0,0,2,0,4,0,7,9,3] [] Required := by
  refine splitGap ?_ step110468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110469⟩, step110470⟩, True.intro⟩, step110471⟩, True.intro⟩, step110472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26698 : Forces 13 101 9 [1,5,8,0,0,2,0,4,0,7,0,3] [] Required := by
  refine splitGap ?_ step58159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58160⟩, step58161⟩, True.intro⟩, step58162⟩, True.intro⟩, step58163⟩, True.intro⟩, step58164⟩, True.intro⟩
  decide +kernel

theorem step58165 : Forces 13 101 10 [1,5,0,8,0,2,0,4,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58166 : Forces 13 101 10 [1,5,9,8,0,2,0,4,0,7,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step58167 : Forces 13 101 10 [1,5,0,8,9,2,0,4,0,7,0,3] [] Required := by
  refine priced 5001 [(345,p 0x3262d464c4a0a94730939439c834618830c2),(172,p 0x19316a2a4a5044839839ca1c318818c2),(345,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step58168 : Forces 13 101 10 [1,5,0,8,0,2,9,4,0,7,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d464a4a04a4e252622394824418820c2),(417,p 0x19316a2a525025271e314824418820c2),(417,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step58169 : Forces 13 101 10 [1,5,0,8,0,2,0,4,9,7,0,3] [] Required := by
  refine priced 10002 [(179,p 0x3262d4316918b41528e622414834618830c2),(178,p 0x3262d4316918b41524e622394834618830c2),(179,p 0x3262d4316918b41524e622394834418820c2),(714,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step110473 : Forces 13 101 11 [1,5,0,8,0,2,0,4,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110474 : Forces 13 101 11 [1,5,10,8,0,2,0,4,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step110475 : Forces 13 101 11 [1,5,0,8,10,2,0,4,0,7,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110476 : Forces 13 101 11 [1,5,0,8,0,2,10,4,0,7,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110477 : Forces 13 101 11 [1,5,0,8,0,2,0,4,10,7,9,3] [] Required := by
  refine priced 9999 [(222,p 0x1524e622414834618830c2),(445,p 0x1324e622394834418820c2),(222,p 0x1324e61e314834418820c2),(333,p 0x1324e61a314824418820c2)] ?_
  decide +kernel

theorem step58170 : Forces 13 101 10 [1,5,0,8,0,2,0,4,0,7,9,3] [] Required := by
  refine splitGap ?_ step110473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110474⟩, True.intro⟩, step110475⟩, True.intro⟩, step110476⟩, True.intro⟩, step110477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26699 : Forces 13 101 9 [1,5,0,8,0,2,0,4,0,7,0,3] [] Required := by
  refine splitGap ?_ step58165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58166⟩, True.intro⟩, step58167⟩, True.intro⟩, step58168⟩, True.intro⟩, step58169⟩, True.intro⟩, step58170⟩, True.intro⟩
  decide +kernel

theorem step58171 : Forces 13 101 10 [1,5,0,0,8,2,0,4,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step58172 : Forces 13 101 10 [1,5,9,0,8,2,0,4,0,7,0,3] [] Required := by
  refine priced 5002 [(349,p 0x3262d464c4a0a94730939488c41862083102),(116,p 0x19316a2a52504483982108),(872,p 0x62d6)] ?_
  decide +kernel

theorem step58173 : Forces 13 101 10 [1,5,0,9,8,2,0,4,0,7,0,3] [] Required := by
  refine priced 5001 [(345,p 0x3262d464c4a0a94730939439c834618830c2),(172,p 0x19316a2a4a5044839839ca1c318818c2),(345,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step58174 : Forces 13 101 10 [1,5,0,0,8,2,9,4,0,7,0,3] [] Required := by
  refine priced 10002 [(200,p 0x3262d464c4a0624e31261492913c718838c2),(333,p 0x19316a325250292712930f24418820c2),(234,p 0x64c5a8a92940d24418820c2),(900,p 0x64c5a8a92940924318818c2),(1066,p 0xb5ac2108)] ?_
  decide +kernel

theorem step58175 : Forces 13 101 10 [1,5,0,0,8,2,0,4,9,7,0,3] [] Required := by
  refine priced 10002 [(580,p 0x3262d4316918b41528e612728f34618830c2),(145,p 0x19316a18b49120e60e728d1c318818c2),(579,p 0xc98b50f1ce60e728d1c318818c2),(290,p 0x64c5a878e73091c318818c2)] ?_
  decide +kernel

theorem step177492 : Forces 13 101 12 [1,5,0,0,8,2,0,4,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step177493 : Forces 13 101 12 [1,5,11,0,8,2,0,4,0,7,9,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step177494 : Forces 13 101 12 [1,5,0,11,8,2,0,4,0,7,9,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step177495 : Forces 13 101 12 [1,5,0,0,8,2,11,4,0,7,9,3] [] Required := by
  refine priced 10001 [(667,p 0x19292812938d1c318818c2),(2666,p 0x14948d1c318818c2)] ?_
  decide +kernel

theorem step177496 : Forces 13 101 12 [1,5,0,0,8,2,0,4,11,7,9,3] [] Required := by
  refine priced 13 [(1,p 0x1728e612728f34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step110478 : Forces 13 101 11 [1,5,0,0,8,2,0,4,0,7,9,3] [] Required := by
  refine splitGap ?_ step177492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177493⟩, step177494⟩, True.intro⟩, True.intro⟩, step177495⟩, True.intro⟩, step177496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58176 : Forces 13 101 10 [1,5,0,0,8,2,0,4,0,7,9,3] [] Required := by
  refine advance 4 6 ?_ step110478
  decide +kernel

theorem step26700 : Forces 13 101 9 [1,5,0,0,8,2,0,4,0,7,0,3] [] Required := by
  refine splitGap ?_ step58171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58172⟩, step58173⟩, True.intro⟩, True.intro⟩, step58174⟩, True.intro⟩, step58175⟩, True.intro⟩, step58176⟩, True.intro⟩
  decide +kernel

theorem step26701 : Forces 13 101 9 [1,5,0,0,0,2,8,4,0,7,0,3] [] Required := by
  refine priced 10002 [(41,p 0x64c5a8c98940a49c524c44f24418820c2),(1143,p 0x64c5a8b94940949c4a4c44f24418820c2),(326,p 0x19316a2a4a5034924318818c2),(531,p 0x64c5a84a523491c318818c2),(530,p 0xb5ac2108)] ?_
  decide +kernel

theorem step26702 : Forces 13 101 9 [1,5,0,0,0,2,0,4,8,7,0,3] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d231682a51cc4cf34618830c2),(694,p 0x64c5a862d231682641cc3cd24418820c2),(104,p 0x19316a2241cc34b1c318818c2),(35,p 0x19316a2239cc34b1c318818c2),(104,p 0x19316a2239cc3491c318818c2),(35,p 0x3262d43491c318818c2)] ?_
  decide +kernel

theorem step58177 : Forces 13 101 10 [1,5,0,0,0,2,0,4,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58178 : Forces 13 101 10 [1,5,9,0,0,2,0,4,0,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step110479 : Forces 13 101 11 [1,5,0,9,0,2,0,4,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110480 : Forces 13 101 11 [1,5,10,9,0,2,0,4,0,7,8,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step110481 : Forces 13 101 11 [1,5,0,9,10,2,0,4,0,7,8,3] [] Required := by
  refine priced 9998 [(556,p 0x64c4a0a94730939441c834618830c2),(277,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step355254 : Forces 13 101 14 [1,5,0,9,0,2,10,4,0,7,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step355255 : Forces 13 101 14 [1,5,13,9,0,2,10,4,0,7,8,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355256 : Forces 13 101 14 [1,5,0,9,13,2,10,4,0,7,8,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step355257 : Forces 13 101 14 [1,5,0,9,0,2,10,4,13,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step265412 : Forces 13 101 13 [1,5,0,9,0,2,10,4,0,7,8,3] [] Required := by
  refine splitGap ?_ step355254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355255⟩, True.intro⟩, step355256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177497 : Forces 13 101 12 [1,5,0,9,0,2,10,4,0,7,8,3] [] Required := by
  refine advance 5 7 ?_ step265412
  decide +kernel

theorem step110482 : Forces 13 101 11 [1,5,0,9,0,2,10,4,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step177497
  decide +kernel

theorem step110483 : Forces 13 101 11 [1,5,0,9,0,2,0,4,10,7,8,3] [] Required := by
  refine priced 9999 [(222,p 0x1524e622414834618830c2),(445,p 0x1324e622394834418820c2),(222,p 0x1324e61e314834418820c2),(333,p 0x1324e61a314824418820c2)] ?_
  decide +kernel

theorem step58179 : Forces 13 101 10 [1,5,0,9,0,2,0,4,0,7,8,3] [] Required := by
  refine splitGap ?_ step110479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110480⟩, True.intro⟩, step110481⟩, True.intro⟩, step110482⟩, True.intro⟩, step110483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58180 : Forces 13 101 10 [1,5,0,0,9,2,0,4,0,7,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step58181 : Forces 13 101 10 [1,5,0,0,0,2,9,4,0,7,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58182 : Forces 13 101 10 [1,5,0,0,0,2,0,4,9,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26703 : Forces 13 101 9 [1,5,0,0,0,2,0,4,0,7,8,3] [] Required := by
  refine splitGap ?_ step58177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58178⟩, step58179⟩, step58180⟩, True.intro⟩, step58181⟩, True.intro⟩, step58182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12144 : Forces 13 101 8 [1,5,0,0,0,2,0,4,0,7,0,3] [] Required := by
  refine splitGap ?_ step26697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26698⟩, step26699⟩, step26700⟩, True.intro⟩, step26701⟩, True.intro⟩, step26702⟩, True.intro⟩, step26703⟩, True.intro⟩
  decide +kernel

theorem step26704 : Forces 13 101 9 [1,5,0,0,0,2,0,4,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58183 : Forces 13 101 10 [1,5,8,0,0,2,0,4,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step58184 : Forces 13 101 10 [1,5,8,9,0,2,0,4,0,0,7,3] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step265413 : Forces 13 101 13 [1,5,8,0,9,2,0,4,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step265414 : Forces 13 101 13 [1,5,8,12,9,2,0,4,0,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step265415 : Forces 13 101 13 [1,5,8,0,9,2,12,4,0,0,7,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step265416 : Forces 13 101 13 [1,5,8,0,9,2,0,4,12,0,7,3] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520992730939478c41862083102),(2308,p 0xa52839ce)] ?_
  decide +kernel

theorem step433421 : Forces 13 101 16 [1,5,8,0,9,2,0,4,0,12,7,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step433422 : Forces 13 101 16 [1,5,8,15,9,2,0,4,0,12,7,3] [] Required := by
  refine priced 10001 [(335,p 0x64c4a0992730839441c8),(439,p 0x3262504c939841ca),(105,p 0x32625044839841ca),(167,p 0x1525282241cc),(460,p 0x1325282241cc)] ?_
  decide +kernel

theorem step433423 : Forces 13 101 16 [1,5,8,0,9,2,15,4,0,12,7,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step433424 : Forces 13 101 16 [1,5,8,0,9,2,0,4,15,12,7,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step406985 : Forces 13 101 15 [1,5,8,0,9,2,0,4,0,12,7,3] [] Required := by
  refine splitGap ?_ step433421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433422⟩, True.intro⟩, True.intro⟩, step433423⟩, True.intro⟩, step433424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355258 : Forces 13 101 14 [1,5,8,0,9,2,0,4,0,12,7,3] [] Required := by
  refine advance 0 3 ?_ step406985
  decide +kernel

theorem step265417 : Forces 13 101 13 [1,5,8,0,9,2,0,4,0,12,7,3] [] Required := by
  refine advance 1 3 ?_ step355258
  decide +kernel

theorem step177498 : Forces 13 101 12 [1,5,8,0,9,2,0,4,0,0,7,3] [] Required := by
  refine splitGap ?_ step265413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265414⟩, True.intro⟩, True.intro⟩, step265415⟩, True.intro⟩, step265416⟩, step265417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110484 : Forces 13 101 11 [1,5,8,0,9,2,0,4,0,0,7,3] [] Required := by
  refine advance 4 6 ?_ step177498
  decide +kernel

theorem step58185 : Forces 13 101 10 [1,5,8,0,9,2,0,4,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110484
  decide +kernel

theorem step58186 : Forces 13 101 10 [1,5,8,0,0,2,9,4,0,0,7,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step58187 : Forces 13 101 10 [1,5,8,0,0,2,0,4,9,0,7,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step177499 : Forces 13 101 12 [1,5,8,0,0,2,0,4,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step177500 : Forces 13 101 12 [1,5,8,11,0,2,0,4,0,9,7,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step177501 : Forces 13 101 12 [1,5,8,0,11,2,0,4,0,9,7,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step177502 : Forces 13 101 12 [1,5,8,0,0,2,11,4,0,9,7,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step177503 : Forces 13 101 12 [1,5,8,0,0,2,0,4,11,9,7,3] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step110485 : Forces 13 101 11 [1,5,8,0,0,2,0,4,0,9,7,3] [] Required := by
  refine splitGap ?_ step177499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177500⟩, step177501⟩, True.intro⟩, step177502⟩, True.intro⟩, step177503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58188 : Forces 13 101 10 [1,5,8,0,0,2,0,4,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step110485
  decide +kernel

theorem step26705 : Forces 13 101 9 [1,5,8,0,0,2,0,4,0,0,7,3] [] Required := by
  refine splitGap ?_ step58183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58184⟩, step58185⟩, True.intro⟩, step58186⟩, True.intro⟩, step58187⟩, step58188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58189 : Forces 13 101 10 [1,5,0,8,0,2,0,4,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58190 : Forces 13 101 10 [1,5,9,8,0,2,0,4,0,0,7,3] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step58191 : Forces 13 101 10 [1,5,0,8,9,2,0,4,0,0,7,3] [] Required := by
  refine priced 51 [(3,p 0x1964c4a0a94730939441c83c618830c2),(1,p 0x1964c4a0992730839439c834618830c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step58192 : Forces 13 101 10 [1,5,0,8,0,2,9,4,0,0,7,3] [] Required := by
  refine priced 10002 [(1667,p 0x1954a4a04a4e252622314824418820c2),(1666,p 0x5294)] ?_
  decide +kernel

theorem step177504 : Forces 13 101 12 [1,5,0,8,0,2,0,4,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265418 : Forces 13 101 13 [1,5,11,8,0,2,0,4,9,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265419 : Forces 13 101 13 [1,5,11,8,12,2,0,4,9,0,7,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step265420 : Forces 13 101 13 [1,5,11,8,0,2,12,4,9,0,7,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step265421 : Forces 13 101 13 [1,5,11,8,0,2,0,4,9,12,7,3] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step177505 : Forces 13 101 12 [1,5,11,8,0,2,0,4,9,0,7,3] [] Required := by
  refine splitGap ?_ step265418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265419⟩, True.intro⟩, step265420⟩, True.intro⟩, True.intro⟩, step265421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177506 : Forces 13 101 12 [1,5,0,8,11,2,0,4,9,0,7,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step177507 : Forces 13 101 12 [1,5,0,8,0,2,11,4,9,0,7,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step177508 : Forces 13 101 12 [1,5,0,8,0,2,0,4,9,11,7,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step110486 : Forces 13 101 11 [1,5,0,8,0,2,0,4,9,0,7,3] [] Required := by
  refine splitGap ?_ step177504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177505⟩, True.intro⟩, step177506⟩, True.intro⟩, step177507⟩, True.intro⟩, True.intro⟩, step177508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58193 : Forces 13 101 10 [1,5,0,8,0,2,0,4,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110486
  decide +kernel

theorem step177509 : Forces 13 101 12 [1,5,0,8,0,2,0,4,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177510 : Forces 13 101 12 [1,5,11,8,0,2,0,4,0,9,7,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step177511 : Forces 13 101 12 [1,5,0,8,11,2,0,4,0,9,7,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step265422 : Forces 13 101 13 [1,5,0,8,0,2,11,4,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step265423 : Forces 13 101 13 [1,5,12,8,0,2,11,4,0,9,7,3] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step265424 : Forces 13 101 13 [1,5,0,8,12,2,11,4,0,9,7,3] [] Required := by
  refine priced 10006 [(417,p 0x32625031271893094944a483c718838c2),(1250,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step265425 : Forces 13 101 13 [1,5,0,8,0,2,11,4,12,9,7,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step177512 : Forces 13 101 12 [1,5,0,8,0,2,11,4,0,9,7,3] [] Required := by
  refine splitGap ?_ step265422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265423⟩, True.intro⟩, step265424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177513 : Forces 13 101 12 [1,5,0,8,0,2,0,4,11,9,7,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step110487 : Forces 13 101 11 [1,5,0,8,0,2,0,4,0,9,7,3] [] Required := by
  refine splitGap ?_ step177509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177510⟩, True.intro⟩, step177511⟩, True.intro⟩, step177512⟩, True.intro⟩, step177513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58194 : Forces 13 101 10 [1,5,0,8,0,2,0,4,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step110487
  decide +kernel

theorem step26706 : Forces 13 101 9 [1,5,0,8,0,2,0,4,0,0,7,3] [] Required := by
  refine splitGap ?_ step58189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58190⟩, True.intro⟩, step58191⟩, True.intro⟩, step58192⟩, True.intro⟩, step58193⟩, step58194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26707 : Forces 13 101 9 [1,5,0,0,8,2,0,4,0,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step26708 : Forces 13 101 9 [1,5,0,0,0,2,8,4,0,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step58195 : Forces 13 101 10 [1,5,0,0,0,2,0,4,8,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step177514 : Forces 13 101 12 [1,5,9,0,0,2,0,4,8,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step355259 : Forces 13 101 14 [1,5,9,11,0,2,0,4,8,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step355260 : Forces 13 101 14 [1,5,9,11,13,2,0,4,8,0,7,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step355261 : Forces 13 101 14 [1,5,9,11,0,2,13,4,8,0,7,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step355262 : Forces 13 101 14 [1,5,9,11,0,2,0,4,8,13,7,3] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step265426 : Forces 13 101 13 [1,5,9,11,0,2,0,4,8,0,7,3] [] Required := by
  refine splitGap ?_ step355259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355260⟩, True.intro⟩, step355261⟩, True.intro⟩, True.intro⟩, step355262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177515 : Forces 13 101 12 [1,5,9,11,0,2,0,4,8,0,7,3] [] Required := by
  refine advance 7 9 ?_ step265426
  decide +kernel

theorem step177516 : Forces 13 101 12 [1,5,9,0,11,2,0,4,8,0,7,3] [] Required := by
  refine priced 61 [(3,p 0xc98a48c520a94730939468c41862083102),(3,p 0xc98a48c520992730839468c41842082102),(1,p 0x52944483982108)] ?_
  decide +kernel

theorem step177517 : Forces 13 101 12 [1,5,9,0,0,2,11,4,8,0,7,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step177518 : Forces 13 101 12 [1,5,9,0,0,2,0,4,8,11,7,3] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step110488 : Forces 13 101 11 [1,5,9,0,0,2,0,4,8,0,7,3] [] Required := by
  refine splitGap ?_ step177514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177515⟩, step177516⟩, True.intro⟩, step177517⟩, True.intro⟩, True.intro⟩, step177518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58196 : Forces 13 101 10 [1,5,9,0,0,2,0,4,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110488
  decide +kernel

theorem step58197 : Forces 13 101 10 [1,5,0,9,0,2,0,4,8,0,7,3] [] Required := by
  refine priced 10002 [(286,p 0x19314918a41528e626414834618830c2),(571,p 0x19314918a41324e622314834418820c2),(286,p 0x192d4914a41324e61a314824418820c2),(286,p 0x18c6)] ?_
  decide +kernel

theorem step58198 : Forces 13 101 10 [1,5,0,0,9,2,0,4,8,0,7,3] [] Required := by
  refine priced 10002 [(667,p 0x19314918a41528e612729134618830c2),(166,p 0x19314918a41324e610728d24318818c2),(1167,p 0xa52818c6),(167,p 0x18c6)] ?_
  decide +kernel

theorem step58199 : Forces 13 101 10 [1,5,0,0,0,2,9,4,8,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x64c524529044f24418820c2),(1,p 0x5a943491c318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step58200 : Forces 13 101 10 [1,5,0,0,0,2,0,4,8,9,7,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26709 : Forces 13 101 9 [1,5,0,0,0,2,0,4,8,0,7,3] [] Required := by
  refine splitGap ?_ step58195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58196⟩, step58197⟩, step58198⟩, True.intro⟩, step58199⟩, True.intro⟩, True.intro⟩, step58200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58201 : Forces 13 101 10 [1,5,0,0,0,2,0,4,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58202 : Forces 13 101 10 [1,5,9,0,0,2,0,4,0,8,7,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step177519 : Forces 13 101 12 [1,5,0,9,0,2,0,4,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177520 : Forces 13 101 12 [1,5,11,9,0,2,0,4,0,8,7,3] [] Required := by
  refine priced 16 [(1,p 0xc96941120e61a3148),(3,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step177521 : Forces 13 101 12 [1,5,0,9,11,2,0,4,0,8,7,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step177522 : Forces 13 101 12 [1,5,0,9,0,2,11,4,0,8,7,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step177523 : Forces 13 101 12 [1,5,0,9,0,2,0,4,11,8,7,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step110489 : Forces 13 101 11 [1,5,0,9,0,2,0,4,0,8,7,3] [] Required := by
  refine splitGap ?_ step177519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177520⟩, True.intro⟩, step177521⟩, True.intro⟩, step177522⟩, True.intro⟩, step177523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58203 : Forces 13 101 10 [1,5,0,9,0,2,0,4,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step110489
  decide +kernel

theorem step265427 : Forces 13 101 13 [1,5,0,0,9,2,0,4,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step265428 : Forces 13 101 13 [1,5,12,0,9,2,0,4,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step355263 : Forces 13 101 14 [1,5,0,12,9,2,0,4,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step355264 : Forces 13 101 14 [1,5,13,12,9,2,0,4,0,8,7,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355265 : Forces 13 101 14 [1,5,0,12,9,2,13,4,0,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step355266 : Forces 13 101 14 [1,5,0,12,9,2,0,4,13,8,7,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step265429 : Forces 13 101 13 [1,5,0,12,9,2,0,4,0,8,7,3] [] Required := by
  refine splitGap ?_ step355263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355265⟩, True.intro⟩, step355266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265430 : Forces 13 101 13 [1,5,0,0,9,2,12,4,0,8,7,3] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step265431 : Forces 13 101 13 [1,5,0,0,9,2,0,4,12,8,7,3] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step177524 : Forces 13 101 12 [1,5,0,0,9,2,0,4,0,8,7,3] [] Required := by
  refine splitGap ?_ step265427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265428⟩, step265429⟩, True.intro⟩, True.intro⟩, step265430⟩, True.intro⟩, step265431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110490 : Forces 13 101 11 [1,5,0,0,9,2,0,4,0,8,7,3] [] Required := by
  refine advance 4 6 ?_ step177524
  decide +kernel

theorem step58204 : Forces 13 101 10 [1,5,0,0,9,2,0,4,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step110490
  decide +kernel

theorem step58205 : Forces 13 101 10 [1,5,0,0,0,2,9,4,0,8,7,3] [] Required := by
  refine collision 5 8 9 11 15 ?_
  decide +kernel

theorem step58206 : Forces 13 101 10 [1,5,0,0,0,2,0,4,9,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26710 : Forces 13 101 9 [1,5,0,0,0,2,0,4,0,8,7,3] [] Required := by
  refine splitGap ?_ step58201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58202⟩, step58203⟩, step58204⟩, True.intro⟩, step58205⟩, True.intro⟩, step58206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12145 : Forces 13 101 8 [1,5,0,0,0,2,0,4,0,0,7,3] [] Required := by
  refine splitGap ?_ step26704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26705⟩, step26706⟩, step26707⟩, True.intro⟩, step26708⟩, True.intro⟩, step26709⟩, step26710⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
