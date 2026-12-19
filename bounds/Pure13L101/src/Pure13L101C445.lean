import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28272 : Forces 13 101 9 [1,5,0,0,0,7,0,2,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60594 : Forces 13 101 10 [1,5,8,0,0,7,0,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step60595 : Forces 13 101 10 [1,5,8,9,0,7,0,2,0,4,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step113151 : Forces 13 101 11 [1,5,8,0,9,7,0,2,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step113152 : Forces 13 101 11 [1,5,8,10,9,7,0,2,0,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step113153 : Forces 13 101 11 [1,5,8,0,9,7,10,2,0,4,0,3] [] Required := by
  refine priced 10002 [(938,p 0x64c5a8a94940949c68a41842082102),(937,p 0x19316a2a52502527162106),(625,p 0xc98b5094a42108)] ?_
  decide +kernel

theorem step113154 : Forces 13 101 11 [1,5,8,0,9,7,0,2,10,4,0,3] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step113155 : Forces 13 101 11 [1,5,8,0,9,7,0,2,0,4,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step60596 : Forces 13 101 10 [1,5,8,0,9,7,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step113151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113152⟩, True.intro⟩, True.intro⟩, step113153⟩, True.intro⟩, step113154⟩, True.intro⟩, step113155⟩, True.intro⟩
  decide +kernel

theorem step60597 : Forces 13 101 10 [1,5,8,0,0,7,9,2,0,4,0,3] [] Required := by
  refine priced 5 [(1,p 0x19316a2a525025271e58841842082102),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step60598 : Forces 13 101 10 [1,5,8,0,0,7,0,2,9,4,0,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step60599 : Forces 13 101 10 [1,5,8,0,0,7,0,2,0,4,9,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step28273 : Forces 13 101 9 [1,5,8,0,0,7,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60595⟩, step60596⟩, True.intro⟩, step60597⟩, True.intro⟩, step60598⟩, True.intro⟩, step60599⟩, True.intro⟩
  decide +kernel

theorem step60600 : Forces 13 101 10 [1,5,0,8,0,7,0,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60601 : Forces 13 101 10 [1,5,9,8,0,7,0,2,0,4,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step60602 : Forces 13 101 10 [1,5,0,8,9,7,0,2,0,4,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60603 : Forces 13 101 10 [1,5,0,8,0,7,9,2,0,4,0,3] [] Required := by
  refine priced 5000 [(263,p 0x3262d464c4a05a4e292622414834518828c2),(329,p 0xc98b51529281e314824418820c2),(66,p 0xc98b51529281a294824418820c2)] ?_
  decide +kernel

theorem step60604 : Forces 13 101 10 [1,5,0,8,0,7,0,2,9,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113156 : Forces 13 101 11 [1,5,0,8,0,7,0,2,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113157 : Forces 13 101 11 [1,5,10,8,0,7,0,2,0,4,9,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step113158 : Forces 13 101 11 [1,5,0,8,10,7,0,2,0,4,9,3] [] Required := by
  refine priced 10005 [(312,p 0x64c4a0a92730839441c834618830c2),(313,p 0x64c4a0a92730839441c834518828c2),(313,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step113159 : Forces 13 101 11 [1,5,0,8,0,7,10,2,0,4,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step113160 : Forces 13 101 11 [1,5,0,8,0,7,0,2,10,4,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60605 : Forces 13 101 10 [1,5,0,8,0,7,0,2,0,4,9,3] [] Required := by
  refine splitGap ?_ step113156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113157⟩, True.intro⟩, step113158⟩, True.intro⟩, step113159⟩, True.intro⟩, step113160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28274 : Forces 13 101 9 [1,5,0,8,0,7,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60601⟩, True.intro⟩, step60602⟩, True.intro⟩, step60603⟩, True.intro⟩, step60604⟩, True.intro⟩, step60605⟩, True.intro⟩
  decide +kernel

theorem step60606 : Forces 13 101 10 [1,5,0,0,8,7,0,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step60607 : Forces 13 101 10 [1,5,9,0,8,7,0,2,0,4,0,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step60608 : Forces 13 101 10 [1,5,0,9,8,7,0,2,0,4,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60609 : Forces 13 101 10 [1,5,0,0,8,7,9,2,0,4,0,3] [] Required := by
  refine priced 9998 [(270,p 0x19316a326250292712931134618830c2),(1081,p 0xc98b515292812938d24318818c2),(811,p 0x64c5a8992940b1c318818c2),(270,p 0xb5ac2108)] ?_
  decide +kernel

theorem step60610 : Forces 13 101 10 [1,5,0,0,8,7,0,2,9,4,0,3] [] Required := by
  refine collision 4 6 7 10 15 ?_
  decide +kernel

theorem step113161 : Forces 13 101 11 [1,5,0,0,8,7,0,2,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step113162 : Forces 13 101 11 [1,5,10,0,8,7,0,2,0,4,9,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step113163 : Forces 13 101 11 [1,5,0,10,8,7,0,2,0,4,9,3] [] Required := by
  refine priced 10005 [(312,p 0x64c4a0a92730839441c834618830c2),(313,p 0x64c4a0a92730839441c834518828c2),(313,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step113164 : Forces 13 101 11 [1,5,0,0,8,7,10,2,0,4,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step113165 : Forces 13 101 11 [1,5,0,0,8,7,0,2,10,4,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60611 : Forces 13 101 10 [1,5,0,0,8,7,0,2,0,4,9,3] [] Required := by
  refine splitGap ?_ step113161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113162⟩, step113163⟩, True.intro⟩, True.intro⟩, step113164⟩, True.intro⟩, step113165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28275 : Forces 13 101 9 [1,5,0,0,8,7,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60607⟩, step60608⟩, True.intro⟩, True.intro⟩, step60609⟩, True.intro⟩, step60610⟩, True.intro⟩, step60611⟩, True.intro⟩
  decide +kernel

theorem step28276 : Forces 13 101 9 [1,5,0,0,0,7,8,2,0,4,0,3] [] Required := by
  refine priced 10002 [(383,p 0x64c5a8c98940b49c524c45134518828c2),(43,p 0x64c5a8c98940a49c524c44d2c418820c2),(595,p 0x3262d454a4a04a4e44d24418820c2),(766,p 0x19316a264a503491c318818c2),(766,p 0xb5ac2108)] ?_
  decide +kernel

theorem step28277 : Forces 13 101 9 [1,5,0,0,0,7,0,2,8,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60612 : Forces 13 101 10 [1,5,0,0,0,7,0,2,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60613 : Forces 13 101 10 [1,5,9,0,0,7,0,2,0,4,8,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step113166 : Forces 13 101 11 [1,5,0,9,0,7,0,2,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113167 : Forces 13 101 11 [1,5,10,9,0,7,0,2,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step358078 : Forces 13 101 14 [1,5,0,9,10,7,0,2,0,4,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step358079 : Forces 13 101 14 [1,5,13,9,10,7,0,2,0,4,8,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step358080 : Forces 13 101 14 [1,5,0,9,10,7,13,2,0,4,8,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step358081 : Forces 13 101 14 [1,5,0,9,10,7,0,2,13,4,8,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step268624 : Forces 13 101 13 [1,5,0,9,10,7,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step358078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358080⟩, True.intro⟩, step358081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180790 : Forces 13 101 12 [1,5,0,9,10,7,0,2,0,4,8,3] [] Required := by
  refine advance 9 11 ?_ step268624
  decide +kernel

theorem step113168 : Forces 13 101 11 [1,5,0,9,10,7,0,2,0,4,8,3] [] Required := by
  refine advance 10 12 ?_ step180790
  decide +kernel

theorem step113169 : Forces 13 101 11 [1,5,0,9,0,7,10,2,0,4,8,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step113170 : Forces 13 101 11 [1,5,0,9,0,7,0,2,10,4,8,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60614 : Forces 13 101 10 [1,5,0,9,0,7,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step113166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113167⟩, True.intro⟩, step113168⟩, True.intro⟩, step113169⟩, True.intro⟩, step113170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113171 : Forces 13 101 11 [1,5,0,0,9,7,0,2,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step113172 : Forces 13 101 11 [1,5,10,0,9,7,0,2,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step358082 : Forces 13 101 14 [1,5,0,10,9,7,0,2,0,4,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step358083 : Forces 13 101 14 [1,5,13,10,9,7,0,2,0,4,8,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step358084 : Forces 13 101 14 [1,5,0,10,9,7,13,2,0,4,8,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step358085 : Forces 13 101 14 [1,5,0,10,9,7,0,2,13,4,8,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step268625 : Forces 13 101 13 [1,5,0,10,9,7,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step358082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358084⟩, True.intro⟩, step358085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180791 : Forces 13 101 12 [1,5,0,10,9,7,0,2,0,4,8,3] [] Required := by
  refine advance 9 11 ?_ step268625
  decide +kernel

theorem step113173 : Forces 13 101 11 [1,5,0,10,9,7,0,2,0,4,8,3] [] Required := by
  refine advance 10 12 ?_ step180791
  decide +kernel

theorem step113174 : Forces 13 101 11 [1,5,0,0,9,7,10,2,0,4,8,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step113175 : Forces 13 101 11 [1,5,0,0,9,7,0,2,10,4,8,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60615 : Forces 13 101 10 [1,5,0,0,9,7,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step113171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113172⟩, step113173⟩, True.intro⟩, True.intro⟩, step113174⟩, True.intro⟩, step113175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60616 : Forces 13 101 10 [1,5,0,0,0,7,9,2,0,4,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60617 : Forces 13 101 10 [1,5,0,0,0,7,0,2,9,4,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step28278 : Forces 13 101 9 [1,5,0,0,0,7,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step60612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60613⟩, step60614⟩, step60615⟩, True.intro⟩, step60616⟩, True.intro⟩, step60617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12952 : Forces 13 101 8 [1,5,0,0,0,7,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step28272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28273⟩, step28274⟩, step28275⟩, True.intro⟩, step28276⟩, True.intro⟩, step28277⟩, True.intro⟩, step28278⟩, True.intro⟩
  decide +kernel

theorem step28279 : Forces 13 101 9 [1,5,0,0,0,0,7,2,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step28280 : Forces 13 101 9 [1,5,8,0,0,0,7,2,0,4,0,3] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c98940a49c8a268a41852082902),(2,p 0x64c5a8a94940949c8a258841842082102),(1,p 0x64c5a86962108)] ?_
  decide +kernel

theorem step113176 : Forces 13 101 11 [1,5,0,8,0,0,7,2,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step113177 : Forces 13 101 11 [1,5,10,8,0,0,7,2,0,4,0,3] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e2948)] ?_
  decide +kernel

theorem step113178 : Forces 13 101 11 [1,5,0,8,10,0,7,2,0,4,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464b4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step113179 : Forces 13 101 11 [1,5,0,8,0,10,7,2,0,4,0,3] [] Required := by
  refine priced 10000 [(659,p 0x3262d464c4a0524e252622414834518828c2),(110,p 0x19316a2a525025272231482c418820c2),(440,p 0x19316a2a525025271a294824418820c2)] ?_
  decide +kernel

theorem step113180 : Forces 13 101 11 [1,5,0,8,0,0,7,2,10,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step180792 : Forces 13 101 12 [1,5,0,8,0,0,7,2,0,4,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step180793 : Forces 13 101 12 [1,5,11,8,0,0,7,2,0,4,10,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step180794 : Forces 13 101 12 [1,5,0,8,11,0,7,2,0,4,10,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e44831441882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step180795 : Forces 13 101 12 [1,5,0,8,0,11,7,2,0,4,10,3] [] Required := by
  refine priced 50 [(3,p 0x64c4a0624e292622414834518828c2),(2,p 0x1529281a294824418820c2),(8,p 0x529418c6)] ?_
  decide +kernel

theorem step180796 : Forces 13 101 12 [1,5,0,8,0,0,7,2,11,4,10,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step113181 : Forces 13 101 11 [1,5,0,8,0,0,7,2,0,4,10,3] [] Required := by
  refine splitGap ?_ step180792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180793⟩, True.intro⟩, step180794⟩, step180795⟩, True.intro⟩, True.intro⟩, step180796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60618 : Forces 13 101 10 [1,5,0,8,0,0,7,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step113176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113177⟩, True.intro⟩, step113178⟩, step113179⟩, True.intro⟩, True.intro⟩, step113180⟩, True.intro⟩, step113181⟩, True.intro⟩
  decide +kernel

theorem step28281 : Forces 13 101 9 [1,5,0,8,0,0,7,2,0,4,0,3] [] Required := by
  refine advance 6 8 ?_ step60618
  decide +kernel

theorem step113182 : Forces 13 101 11 [1,5,0,0,8,0,7,2,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180797 : Forces 13 101 12 [1,5,10,0,8,0,7,2,0,4,0,3] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step180798 : Forces 13 101 12 [1,5,10,11,8,0,7,2,0,4,0,3] [] Required := by
  refine priced 10002 [(588,p 0x3262d464a4a0524e4483143988),(294,p 0x3262d454a4a0524e4483143988),(589,p 0x19316a2a5250292722398a)] ?_
  decide +kernel

theorem step180799 : Forces 13 101 12 [1,5,10,0,8,11,7,2,0,4,0,3] [] Required := by
  refine priced 25 [(4,p 0x64c5a8a94940949c58a41842082102),(1,p 0x64c5a8a94940949c2108)] ?_
  decide +kernel

theorem step180800 : Forces 13 101 12 [1,5,10,0,8,0,7,2,11,4,0,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step180801 : Forces 13 101 12 [1,5,10,0,8,0,7,2,0,4,11,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step113183 : Forces 13 101 11 [1,5,10,0,8,0,7,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step180797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180798⟩, True.intro⟩, step180799⟩, True.intro⟩, True.intro⟩, step180800⟩, True.intro⟩, step180801⟩, True.intro⟩
  decide +kernel

theorem step113184 : Forces 13 101 11 [1,5,0,10,8,0,7,2,0,4,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464b4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step113185 : Forces 13 101 11 [1,5,0,0,8,10,7,2,0,4,0,3] [] Required := by
  refine priced 9997 [(526,p 0x3262d464c4a0624e29261292913c618830c2),(1053,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step113186 : Forces 13 101 11 [1,5,0,0,8,0,7,2,10,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step180802 : Forces 13 101 12 [1,5,0,0,8,0,7,2,0,4,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180803 : Forces 13 101 12 [1,5,11,0,8,0,7,2,0,4,10,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step180804 : Forces 13 101 12 [1,5,0,11,8,0,7,2,0,4,10,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e44831441882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step180805 : Forces 13 101 12 [1,5,0,0,8,11,7,2,0,4,10,3] [] Required := by
  refine priced 16 [(1,p 0x3262502d2714931134518828c2),(1,p 0x992940b1c318818c2),(1,p 0x12948b1c318818c2)] ?_
  decide +kernel

theorem step180806 : Forces 13 101 12 [1,5,0,0,8,0,7,2,11,4,10,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step113187 : Forces 13 101 11 [1,5,0,0,8,0,7,2,0,4,10,3] [] Required := by
  refine splitGap ?_ step180802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180803⟩, step180804⟩, True.intro⟩, step180805⟩, True.intro⟩, True.intro⟩, step180806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60619 : Forces 13 101 10 [1,5,0,0,8,0,7,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step113182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113183⟩, step113184⟩, True.intro⟩, step113185⟩, True.intro⟩, True.intro⟩, step113186⟩, True.intro⟩, step113187⟩, True.intro⟩
  decide +kernel

theorem step28282 : Forces 13 101 9 [1,5,0,0,8,0,7,2,0,4,0,3] [] Required := by
  refine advance 6 8 ?_ step60619
  decide +kernel

theorem step28283 : Forces 13 101 9 [1,5,0,0,0,8,7,2,0,4,0,3] [] Required := by
  refine priced 10002 [(383,p 0x64c5a8c98940b49c524c45134518828c2),(43,p 0x64c5a8c98940a49c524c44d2c418820c2),(595,p 0x3262d454a4a04a4e44d24418820c2),(766,p 0x19316a264a503491c318818c2),(766,p 0xb5ac2108)] ?_
  decide +kernel

theorem step28284 : Forces 13 101 9 [1,5,0,0,0,0,7,2,8,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step28285 : Forces 13 101 9 [1,5,0,0,0,0,7,2,0,4,8,3] [] Required := by
  refine priced 25 [(1,p 0x19312818939344d2c518828c2),(1,p 0x19312816939344d2c418820c2),(9,p 0x1a59218c6)] ?_
  decide +kernel

theorem step12953 : Forces 13 101 8 [1,5,0,0,0,0,7,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step28279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28280⟩, step28281⟩, step28282⟩, step28283⟩, True.intro⟩, True.intro⟩, step28284⟩, True.intro⟩, step28285⟩, True.intro⟩
  decide +kernel

theorem step12954 : Forces 13 101 8 [1,5,0,0,0,0,0,2,7,4,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step28286 : Forces 13 101 9 [1,5,0,0,0,0,0,2,0,4,7,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step28287 : Forces 13 101 9 [1,5,8,0,0,0,0,2,0,4,7,3] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step60620 : Forces 13 101 10 [1,5,0,8,0,0,0,2,0,4,7,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step60621 : Forces 13 101 10 [1,5,9,8,0,0,0,2,0,4,7,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step268626 : Forces 13 101 13 [1,5,0,8,9,0,0,2,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step268627 : Forces 13 101 13 [1,5,12,8,9,0,0,2,0,4,7,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step358086 : Forces 13 101 14 [1,5,0,8,9,12,0,2,0,4,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step358087 : Forces 13 101 14 [1,5,13,8,9,12,0,2,0,4,7,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step445114 : Forces 13 101 17 [1,5,0,8,9,12,13,2,0,4,7,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445115 : Forces 13 101 17 [1,5,16,8,9,12,13,2,0,4,7,3] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step445116 : Forces 13 101 17 [1,5,0,8,9,12,13,2,16,4,7,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step434002 : Forces 13 101 16 [1,5,0,8,9,12,13,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step445114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408404 : Forces 13 101 15 [1,5,0,8,9,12,13,2,0,4,7,3] [] Required := by
  refine advance 6 8 ?_ step434002
  decide +kernel

theorem step358088 : Forces 13 101 14 [1,5,0,8,9,12,13,2,0,4,7,3] [] Required := by
  refine advance 9 12 ?_ step408404
  decide +kernel

theorem step358089 : Forces 13 101 14 [1,5,0,8,9,12,0,2,13,4,7,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step268628 : Forces 13 101 13 [1,5,0,8,9,12,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step358086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358088⟩, True.intro⟩, step358089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268629 : Forces 13 101 13 [1,5,0,8,9,0,12,2,0,4,7,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step268630 : Forces 13 101 13 [1,5,0,8,9,0,0,2,12,4,7,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step180807 : Forces 13 101 12 [1,5,0,8,9,0,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step268626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268627⟩, True.intro⟩, True.intro⟩, step268628⟩, step268629⟩, True.intro⟩, step268630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113188 : Forces 13 101 11 [1,5,0,8,9,0,0,2,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step180807
  decide +kernel

theorem step60622 : Forces 13 101 10 [1,5,0,8,9,0,0,2,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step113188
  decide +kernel

theorem step268631 : Forces 13 101 13 [1,5,0,8,0,9,0,2,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step268632 : Forces 13 101 13 [1,5,12,8,0,9,0,2,0,4,7,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a2948)] ?_
  decide +kernel

theorem step358090 : Forces 13 101 14 [1,5,0,8,12,9,0,2,0,4,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step358091 : Forces 13 101 14 [1,5,13,8,12,9,0,2,0,4,7,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step445117 : Forces 13 101 17 [1,5,0,8,12,9,13,2,0,4,7,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445118 : Forces 13 101 17 [1,5,16,8,12,9,13,2,0,4,7,3] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step445119 : Forces 13 101 17 [1,5,0,8,12,9,13,2,16,4,7,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step434003 : Forces 13 101 16 [1,5,0,8,12,9,13,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step445117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408405 : Forces 13 101 15 [1,5,0,8,12,9,13,2,0,4,7,3] [] Required := by
  refine advance 6 8 ?_ step434003
  decide +kernel

theorem step358092 : Forces 13 101 14 [1,5,0,8,12,9,13,2,0,4,7,3] [] Required := by
  refine advance 9 12 ?_ step408405
  decide +kernel

theorem step358093 : Forces 13 101 14 [1,5,0,8,12,9,0,2,13,4,7,3] [] Required := by
  refine collision 3 6 7 12 29 ?_
  decide +kernel

theorem step268633 : Forces 13 101 13 [1,5,0,8,12,9,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step358090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358092⟩, True.intro⟩, step358093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268634 : Forces 13 101 13 [1,5,0,8,0,9,12,2,0,4,7,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step268635 : Forces 13 101 13 [1,5,0,8,0,9,0,2,12,4,7,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step180808 : Forces 13 101 12 [1,5,0,8,0,9,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step268631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268632⟩, True.intro⟩, step268633⟩, True.intro⟩, step268634⟩, True.intro⟩, step268635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113189 : Forces 13 101 11 [1,5,0,8,0,9,0,2,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step180808
  decide +kernel

theorem step60623 : Forces 13 101 10 [1,5,0,8,0,9,0,2,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step113189
  decide +kernel

theorem step60624 : Forces 13 101 10 [1,5,0,8,0,0,9,2,0,4,7,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step60625 : Forces 13 101 10 [1,5,0,8,0,0,0,2,9,4,7,3] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step28288 : Forces 13 101 9 [1,5,0,8,0,0,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step60620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60621⟩, True.intro⟩, step60622⟩, step60623⟩, step60624⟩, True.intro⟩, step60625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60626 : Forces 13 101 10 [1,5,0,0,8,0,0,2,0,4,7,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60627 : Forces 13 101 10 [1,5,9,0,8,0,0,2,0,4,7,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step268636 : Forces 13 101 13 [1,5,0,9,8,0,0,2,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step268637 : Forces 13 101 13 [1,5,12,9,8,0,0,2,0,4,7,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step358094 : Forces 13 101 14 [1,5,0,9,8,12,0,2,0,4,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step358095 : Forces 13 101 14 [1,5,13,9,8,12,0,2,0,4,7,3] [] Required := by
  refine priced 9 [(1,p 0x3262504c839841ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step445120 : Forces 13 101 17 [1,5,0,9,8,12,13,2,0,4,7,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445121 : Forces 13 101 17 [1,5,16,9,8,12,13,2,0,4,7,3] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step445122 : Forces 13 101 17 [1,5,0,9,8,12,13,2,16,4,7,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step434004 : Forces 13 101 16 [1,5,0,9,8,12,13,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step445120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408406 : Forces 13 101 15 [1,5,0,9,8,12,13,2,0,4,7,3] [] Required := by
  refine advance 6 8 ?_ step434004
  decide +kernel

theorem step358096 : Forces 13 101 14 [1,5,0,9,8,12,13,2,0,4,7,3] [] Required := by
  refine advance 9 12 ?_ step408406
  decide +kernel

theorem step358097 : Forces 13 101 14 [1,5,0,9,8,12,0,2,13,4,7,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step268638 : Forces 13 101 13 [1,5,0,9,8,12,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step358094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358096⟩, True.intro⟩, step358097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268639 : Forces 13 101 13 [1,5,0,9,8,0,12,2,0,4,7,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step268640 : Forces 13 101 13 [1,5,0,9,8,0,0,2,12,4,7,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step180809 : Forces 13 101 12 [1,5,0,9,8,0,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step268636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268637⟩, True.intro⟩, True.intro⟩, step268638⟩, step268639⟩, True.intro⟩, step268640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113190 : Forces 13 101 11 [1,5,0,9,8,0,0,2,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step180809
  decide +kernel

theorem step60628 : Forces 13 101 10 [1,5,0,9,8,0,0,2,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step113190
  decide +kernel

theorem step268641 : Forces 13 101 13 [1,5,0,0,8,9,0,2,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step268642 : Forces 13 101 13 [1,5,12,0,8,9,0,2,0,4,7,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step358098 : Forces 13 101 14 [1,5,0,12,8,9,0,2,0,4,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step434005 : Forces 13 101 16 [1,5,13,12,8,9,0,2,0,4,7,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step434006 : Forces 13 101 16 [1,5,13,12,8,9,15,2,0,4,7,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step434007 : Forces 13 101 16 [1,5,13,12,8,9,0,2,15,4,7,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step408407 : Forces 13 101 15 [1,5,13,12,8,9,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step434005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434006⟩, True.intro⟩, step434007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358099 : Forces 13 101 14 [1,5,13,12,8,9,0,2,0,4,7,3] [] Required := by
  refine advance 9 12 ?_ step408407
  decide +kernel

theorem step445123 : Forces 13 101 17 [1,5,0,12,8,9,13,2,0,4,7,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445124 : Forces 13 101 17 [1,5,16,12,8,9,13,2,0,4,7,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step445125 : Forces 13 101 17 [1,5,0,12,8,9,13,2,16,4,7,3] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step434008 : Forces 13 101 16 [1,5,0,12,8,9,13,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step445123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408408 : Forces 13 101 15 [1,5,0,12,8,9,13,2,0,4,7,3] [] Required := by
  refine advance 6 8 ?_ step434008
  decide +kernel

theorem step358100 : Forces 13 101 14 [1,5,0,12,8,9,13,2,0,4,7,3] [] Required := by
  refine advance 9 12 ?_ step408408
  decide +kernel

theorem step358101 : Forces 13 101 14 [1,5,0,12,8,9,0,2,13,4,7,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step268643 : Forces 13 101 13 [1,5,0,12,8,9,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step358098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358100⟩, True.intro⟩, step358101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268644 : Forces 13 101 13 [1,5,0,0,8,9,12,2,0,4,7,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step268645 : Forces 13 101 13 [1,5,0,0,8,9,0,2,12,4,7,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step180810 : Forces 13 101 12 [1,5,0,0,8,9,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step268641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268642⟩, step268643⟩, True.intro⟩, True.intro⟩, step268644⟩, True.intro⟩, step268645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113191 : Forces 13 101 11 [1,5,0,0,8,9,0,2,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step180810
  decide +kernel

theorem step60629 : Forces 13 101 10 [1,5,0,0,8,9,0,2,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step113191
  decide +kernel

theorem step60630 : Forces 13 101 10 [1,5,0,0,8,0,9,2,0,4,7,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step60631 : Forces 13 101 10 [1,5,0,0,8,0,0,2,9,4,7,3] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step28289 : Forces 13 101 9 [1,5,0,0,8,0,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step60626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60627⟩, step60628⟩, True.intro⟩, step60629⟩, step60630⟩, True.intro⟩, step60631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60632 : Forces 13 101 10 [1,5,0,0,0,8,0,2,0,4,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60633 : Forces 13 101 10 [1,5,9,0,0,8,0,2,0,4,7,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step268646 : Forces 13 101 13 [1,5,0,9,0,8,0,2,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step268647 : Forces 13 101 13 [1,5,12,9,0,8,0,2,0,4,7,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a2948)] ?_
  decide +kernel

theorem step358102 : Forces 13 101 14 [1,5,0,9,12,8,0,2,0,4,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step434009 : Forces 13 101 16 [1,5,13,9,12,8,0,2,0,4,7,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step445126 : Forces 13 101 17 [1,5,13,9,12,8,15,2,0,4,7,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step445127 : Forces 13 101 17 [1,5,13,9,12,8,15,2,16,4,7,3] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step434010 : Forces 13 101 16 [1,5,13,9,12,8,15,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step445126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434011 : Forces 13 101 16 [1,5,13,9,12,8,0,2,15,4,7,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step408409 : Forces 13 101 15 [1,5,13,9,12,8,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step434009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434010⟩, True.intro⟩, step434011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358103 : Forces 13 101 14 [1,5,13,9,12,8,0,2,0,4,7,3] [] Required := by
  refine advance 9 12 ?_ step408409
  decide +kernel

theorem step358104 : Forces 13 101 14 [1,5,0,9,12,8,13,2,0,4,7,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step358105 : Forces 13 101 14 [1,5,0,9,12,8,0,2,13,4,7,3] [] Required := by
  refine collision 3 6 7 12 29 ?_
  decide +kernel

theorem step268648 : Forces 13 101 13 [1,5,0,9,12,8,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step358102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358104⟩, True.intro⟩, step358105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268649 : Forces 13 101 13 [1,5,0,9,0,8,12,2,0,4,7,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step268650 : Forces 13 101 13 [1,5,0,9,0,8,0,2,12,4,7,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step180811 : Forces 13 101 12 [1,5,0,9,0,8,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step268646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268647⟩, True.intro⟩, step268648⟩, True.intro⟩, step268649⟩, True.intro⟩, step268650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113192 : Forces 13 101 11 [1,5,0,9,0,8,0,2,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step180811
  decide +kernel

theorem step60634 : Forces 13 101 10 [1,5,0,9,0,8,0,2,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step113192
  decide +kernel

theorem step268651 : Forces 13 101 13 [1,5,0,0,9,8,0,2,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step268652 : Forces 13 101 13 [1,5,12,0,9,8,0,2,0,4,7,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step358106 : Forces 13 101 14 [1,5,0,12,9,8,0,2,0,4,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step434012 : Forces 13 101 16 [1,5,13,12,9,8,0,2,0,4,7,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step434013 : Forces 13 101 16 [1,5,13,12,9,8,15,2,0,4,7,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step434014 : Forces 13 101 16 [1,5,13,12,9,8,0,2,15,4,7,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step408410 : Forces 13 101 15 [1,5,13,12,9,8,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step434012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434013⟩, True.intro⟩, step434014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358107 : Forces 13 101 14 [1,5,13,12,9,8,0,2,0,4,7,3] [] Required := by
  refine advance 9 12 ?_ step408410
  decide +kernel

theorem step358108 : Forces 13 101 14 [1,5,0,12,9,8,13,2,0,4,7,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step358109 : Forces 13 101 14 [1,5,0,12,9,8,0,2,13,4,7,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step268653 : Forces 13 101 13 [1,5,0,12,9,8,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step358106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358108⟩, True.intro⟩, step358109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268654 : Forces 13 101 13 [1,5,0,0,9,8,12,2,0,4,7,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step268655 : Forces 13 101 13 [1,5,0,0,9,8,0,2,12,4,7,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step180812 : Forces 13 101 12 [1,5,0,0,9,8,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step268651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268652⟩, step268653⟩, True.intro⟩, True.intro⟩, step268654⟩, True.intro⟩, step268655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113193 : Forces 13 101 11 [1,5,0,0,9,8,0,2,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step180812
  decide +kernel

theorem step60635 : Forces 13 101 10 [1,5,0,0,9,8,0,2,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step113193
  decide +kernel

theorem step60636 : Forces 13 101 10 [1,5,0,0,0,8,9,2,0,4,7,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step60637 : Forces 13 101 10 [1,5,0,0,0,8,0,2,9,4,7,3] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step28290 : Forces 13 101 9 [1,5,0,0,0,8,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step60632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60633⟩, step60634⟩, step60635⟩, True.intro⟩, step60636⟩, True.intro⟩, step60637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28291 : Forces 13 101 9 [1,5,0,0,0,0,8,2,0,4,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step28292 : Forces 13 101 9 [1,5,0,0,0,0,0,2,8,4,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step12955 : Forces 13 101 8 [1,5,0,0,0,0,0,2,0,4,7,3] [] Required := by
  refine splitGap ?_ step28286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28287⟩, step28288⟩, step28289⟩, step28290⟩, step28291⟩, True.intro⟩, step28292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2275 : Forces 13 101 6 [1,0,5,0,0,0,0,2,0,4,0,3] [] Required := by
  refine priced 10000 [(714,p 0x19316a32625055144d1883162882),(357,p 0x19316a2a525045134b10830e1882),(358,p 0x19316a264a5045134b10830e1882),(357,p 0x19316a264a5045134910830e1882)] ?_
  decide +kernel

end Pure13L101
