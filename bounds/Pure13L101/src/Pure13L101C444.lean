import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12941 : Forces 13 101 8 [1,0,0,0,0,4,0,2,0,6,5,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step12942 : Forces 13 101 8 [1,7,0,0,0,4,0,2,0,6,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12943 : Forces 13 101 8 [1,0,7,0,0,4,0,2,0,6,5,3] [] Required := by
  refine priced 10 [(1,p 0x1931282241cc44d1883122082),(1,p 0x1325282241cc34910830e1882)] ?_
  decide +kernel

theorem step60540 : Forces 13 101 10 [1,0,0,7,0,4,0,2,0,6,5,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step268617 : Forces 13 101 13 [1,9,0,7,0,4,0,2,0,6,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step358062 : Forces 13 101 14 [1,9,12,7,0,4,0,2,0,6,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step433999 : Forces 13 101 16 [1,9,12,7,13,4,0,2,0,6,5,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step434000 : Forces 13 101 16 [1,9,12,7,13,4,15,2,0,6,5,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step434001 : Forces 13 101 16 [1,9,12,7,13,4,0,2,15,6,5,3] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step408403 : Forces 13 101 15 [1,9,12,7,13,4,0,2,0,6,5,3] [] Required := by
  refine splitGap ?_ step433999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434000⟩, True.intro⟩, step434001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358063 : Forces 13 101 14 [1,9,12,7,13,4,0,2,0,6,5,3] [] Required := by
  refine advance 9 12 ?_ step408403
  decide +kernel

theorem step358064 : Forces 13 101 14 [1,9,12,7,0,4,13,2,0,6,5,3] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step358065 : Forces 13 101 14 [1,9,12,7,0,4,0,2,13,6,5,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step268618 : Forces 13 101 13 [1,9,12,7,0,4,0,2,0,6,5,3] [] Required := by
  refine splitGap ?_ step358062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358063⟩, True.intro⟩, step358064⟩, True.intro⟩, step358065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358066 : Forces 13 101 14 [1,9,0,7,12,4,0,2,0,6,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step358067 : Forces 13 101 14 [1,9,13,7,12,4,0,2,0,6,5,3] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step358068 : Forces 13 101 14 [1,9,0,7,12,4,13,2,0,6,5,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step358069 : Forces 13 101 14 [1,9,0,7,12,4,0,2,13,6,5,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step268619 : Forces 13 101 13 [1,9,0,7,12,4,0,2,0,6,5,3] [] Required := by
  refine splitGap ?_ step358066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358068⟩, True.intro⟩, step358069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268620 : Forces 13 101 13 [1,9,0,7,0,4,12,2,0,6,5,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step268621 : Forces 13 101 13 [1,9,0,7,0,4,0,2,12,6,5,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step180772 : Forces 13 101 12 [1,9,0,7,0,4,0,2,0,6,5,3] [] Required := by
  refine splitGap ?_ step268617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268618⟩, True.intro⟩, step268619⟩, True.intro⟩, step268620⟩, True.intro⟩, step268621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113117 : Forces 13 101 11 [1,9,0,7,0,4,0,2,0,6,5,3] [] Required := by
  refine advance 9 11 ?_ step180772
  decide +kernel

theorem step60541 : Forces 13 101 10 [1,9,0,7,0,4,0,2,0,6,5,3] [] Required := by
  refine advance 0 2 ?_ step113117
  decide +kernel

theorem step60542 : Forces 13 101 10 [1,0,9,7,0,4,0,2,0,6,5,3] [] Required := by
  refine priced 10000 [(769,p 0xc98941320e622314818a3122082),(385,p 0x54a4a0890730d18a4122082),(769,p 0x4c94a0890730d14a40e1882)] ?_
  decide +kernel

theorem step60543 : Forces 13 101 10 [1,0,0,7,9,4,0,2,0,6,5,3] [] Required := by
  refine priced 61 [(1,p 0xc98941524e610728839069a3082),(3,p 0xc98941524e61072883906962882),(1,p 0xc98941324e61072883906962882),(1,p 0xc96941120e61072873905962882)] ?_
  decide +kernel

theorem step60544 : Forces 13 101 10 [1,0,0,7,0,4,9,2,0,6,5,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step60545 : Forces 13 101 10 [1,0,0,7,0,4,0,2,9,6,5,3] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step28250 : Forces 13 101 9 [1,0,0,7,0,4,0,2,0,6,5,3] [] Required := by
  refine splitGap ?_ step60540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60541⟩, step60542⟩, True.intro⟩, step60543⟩, True.intro⟩, step60544⟩, True.intro⟩, step60545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12944 : Forces 13 101 8 [1,0,0,7,0,4,0,2,0,6,5,3] [] Required := by
  refine advance 10 12 ?_ step28250
  decide +kernel

theorem step12945 : Forces 13 101 8 [1,0,0,0,7,4,0,2,0,6,5,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step12946 : Forces 13 101 8 [1,0,0,0,0,4,7,2,0,6,5,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step12947 : Forces 13 101 8 [1,0,0,0,0,4,0,2,7,6,5,3] [] Required := by
  refine priced 18 [(1,p 0x4c939889e5962882),(1,p 0x4c839879a4922082),(1,p 0x44739869638e1882)] ?_
  decide +kernel

theorem step5949 : Forces 13 101 7 [1,0,0,0,0,4,0,2,0,6,5,3] [] Required := by
  refine splitGap ?_ step12941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12942⟩, step12943⟩, step12944⟩, step12945⟩, True.intro⟩, step12946⟩, True.intro⟩, step12947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step721 : Forces 13 101 5 [1,0,0,0,0,0,4,2,0,0,0,3] [] Required := by
  refine priced 10002 [(484,p 0x32cb262503127268a25962882),(403,p 0x32caa52502527228965922082),(565,p 0x32ca64a5025272269648e1882),(483,p 0x19294a1a59238a1082),(81,p 0xc5ac59238a1082),(161,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step722 : Forces 13 101 5 [1,0,0,0,0,0,0,2,4,0,0,3] [] Required := by
  refine priced 10001 [(828,p 0x32c98a48c520aa699a6962882),(64,p 0x32c98a48c5209a699a5922082),(127,p 0x32c98a48c5209a66964922082),(127,p 0x18b59118c61248e1882),(383,p 0xc5ac318c10840a1082)] ?_
  decide +kernel

theorem step2273 : Forces 13 101 6 [1,0,0,0,0,0,0,2,0,4,0,3] [5] Required := by
  refine priced 18 [(1,p 0x3262d464c4a09a689e5962882),(1,p 0x3262d46494a09a279a4922082),(1,p 0x3262d44c94a089e69638e1882)] ?_
  decide +kernel

theorem step12948 : Forces 13 101 8 [1,5,0,0,0,0,0,2,0,4,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step28251 : Forces 13 101 9 [1,5,7,0,0,0,0,2,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step28252 : Forces 13 101 9 [1,5,7,8,0,0,0,2,0,4,0,3] [] Required := by
  refine priced 4 [(1,p 0xc98b51529282289a2948)] ?_
  decide +kernel

theorem step60546 : Forces 13 101 10 [1,5,7,0,8,0,0,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step60547 : Forces 13 101 10 [1,5,7,9,8,0,0,2,0,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step113118 : Forces 13 101 11 [1,5,7,0,8,9,0,2,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step113119 : Forces 13 101 11 [1,5,7,10,8,9,0,2,0,4,0,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step113120 : Forces 13 101 11 [1,5,7,0,8,9,10,2,0,4,0,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step113121 : Forces 13 101 11 [1,5,7,0,8,9,0,2,10,4,0,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step113122 : Forces 13 101 11 [1,5,7,0,8,9,0,2,0,4,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step60548 : Forces 13 101 10 [1,5,7,0,8,9,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step113118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113119⟩, True.intro⟩, True.intro⟩, step113120⟩, True.intro⟩, step113121⟩, True.intro⟩, step113122⟩, True.intro⟩
  decide +kernel

theorem step60549 : Forces 13 101 10 [1,5,7,0,8,0,9,2,0,4,0,3] [] Required := by
  refine priced 10001 [(290,p 0x3262d464c4a0524e4c831468a41852082902),(435,p 0x3262d464b4a0524e44831468a41852082902),(579,p 0x3262d454a4a04a4e44831458a41842082102),(1160,p 0xc5ac318c)] ?_
  decide +kernel

theorem step60550 : Forces 13 101 10 [1,5,7,0,8,0,0,2,9,4,0,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step60551 : Forces 13 101 10 [1,5,7,0,8,0,0,2,0,4,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step28253 : Forces 13 101 9 [1,5,7,0,8,0,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60547⟩, True.intro⟩, step60548⟩, step60549⟩, True.intro⟩, step60550⟩, True.intro⟩, step60551⟩, True.intro⟩
  decide +kernel

theorem step28254 : Forces 13 101 9 [1,5,7,0,0,8,0,2,0,4,0,3] [] Required := by
  refine priced 8 [(1,p 0x64c5a8a94941120e61a58841842082102),(1,p 0x19316a2a52504483986962106)] ?_
  decide +kernel

theorem step28255 : Forces 13 101 9 [1,5,7,0,0,0,8,2,0,4,0,3] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c98940a49c8a268a41852082902),(2,p 0x64c5a8a94940949c8a258841842082102),(1,p 0x64c5a86962108)] ?_
  decide +kernel

theorem step28256 : Forces 13 101 9 [1,5,7,0,0,0,0,2,8,4,0,3] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step28257 : Forces 13 101 9 [1,5,7,0,0,0,0,2,0,4,8,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step12949 : Forces 13 101 8 [1,5,7,0,0,0,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step28251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28252⟩, step28253⟩, step28254⟩, step28255⟩, True.intro⟩, step28256⟩, True.intro⟩, step28257⟩, True.intro⟩
  decide +kernel

theorem step28258 : Forces 13 101 9 [1,5,0,7,0,0,0,2,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step28259 : Forces 13 101 9 [1,5,8,7,0,0,0,2,0,4,0,3] [] Required := by
  refine priced 4 [(1,p 0xc98b51529282289a2948)] ?_
  decide +kernel

theorem step28260 : Forces 13 101 9 [1,5,0,7,8,0,0,2,0,4,0,3] [] Required := by
  refine priced 9998 [(148,p 0x64c5a8c9894174c8314418834618830c2),(98,p 0x64c5a8c9894154c8314418834618830c2),(148,p 0x64c5a8c9894154c8314418834518828c2),(197,p 0x64c5a8c989415448314418834518828c2),(49,p 0x64c5a8c969415448314418834518828c2),(148,p 0x64c5a8c96941544831441882c518828c2),(197,p 0x64c5a8c96941544831431882c518828c2)] ?_
  decide +kernel

theorem step60552 : Forces 13 101 10 [1,5,0,7,0,8,0,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60553 : Forces 13 101 10 [1,5,9,7,0,8,0,2,0,4,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step60554 : Forces 13 101 10 [1,5,0,7,9,8,0,2,0,4,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60555 : Forces 13 101 10 [1,5,0,7,0,8,9,2,0,4,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0xc98b51529281a314824418820c2)] ?_
  decide +kernel

theorem step60556 : Forces 13 101 10 [1,5,0,7,0,8,0,2,9,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113123 : Forces 13 101 11 [1,5,0,7,0,8,0,2,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113124 : Forces 13 101 11 [1,5,10,7,0,8,0,2,0,4,9,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step113125 : Forces 13 101 11 [1,5,0,7,10,8,0,2,0,4,9,3] [] Required := by
  refine priced 10005 [(312,p 0x64c4a0a92730839441c834618830c2),(313,p 0x64c4a0a92730839441c834518828c2),(313,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step113126 : Forces 13 101 11 [1,5,0,7,0,8,10,2,0,4,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step113127 : Forces 13 101 11 [1,5,0,7,0,8,0,2,10,4,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60557 : Forces 13 101 10 [1,5,0,7,0,8,0,2,0,4,9,3] [] Required := by
  refine splitGap ?_ step113123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113124⟩, True.intro⟩, step113125⟩, True.intro⟩, step113126⟩, True.intro⟩, step113127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28261 : Forces 13 101 9 [1,5,0,7,0,8,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60553⟩, True.intro⟩, step60554⟩, True.intro⟩, step60555⟩, True.intro⟩, step60556⟩, True.intro⟩, step60557⟩, True.intro⟩
  decide +kernel

theorem step60558 : Forces 13 101 10 [1,5,0,7,0,0,8,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step60559 : Forces 13 101 10 [1,5,9,7,0,0,8,2,0,4,0,3] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e2948),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step60560 : Forces 13 101 10 [1,5,0,7,9,0,8,2,0,4,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e4c8314418834518828c2),(527,p 0x3262d464b4a04a4e44831439882c518828c2),(2105,p 0x5ad6)] ?_
  decide +kernel

theorem step60561 : Forces 13 101 10 [1,5,0,7,0,9,8,2,0,4,0,3] [] Required := by
  refine priced 9997 [(714,p 0x3262d464c4a0524e252622414834518828c2),(357,p 0x19316a2a525025271a294824418820c2),(119,p 0xc98b51525281a294824418820c2),(2381,p 0x5ad6)] ?_
  decide +kernel

theorem step60562 : Forces 13 101 10 [1,5,0,7,0,0,8,2,9,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step180773 : Forces 13 101 12 [1,5,0,7,0,0,8,2,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step180774 : Forces 13 101 12 [1,5,11,7,0,0,8,2,0,4,9,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step180775 : Forces 13 101 12 [1,5,0,7,11,0,8,2,0,4,9,3] [] Required := by
  refine priced 9997 [(952,p 0x64c4a0524e44831441882c518828c2),(238,p 0x13252822318a24418820c2),(477,p 0x318c)] ?_
  decide +kernel

theorem step180776 : Forces 13 101 12 [1,5,0,7,0,11,8,2,0,4,9,3] [] Required := by
  refine priced 50 [(3,p 0x64c4a0624e292622414834518828c2),(2,p 0x1529281a294824418820c2),(8,p 0x529418c6)] ?_
  decide +kernel

theorem step180777 : Forces 13 101 12 [1,5,0,7,0,0,8,2,11,4,9,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step113128 : Forces 13 101 11 [1,5,0,7,0,0,8,2,0,4,9,3] [] Required := by
  refine splitGap ?_ step180773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180774⟩, True.intro⟩, step180775⟩, step180776⟩, True.intro⟩, True.intro⟩, step180777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60563 : Forces 13 101 10 [1,5,0,7,0,0,8,2,0,4,9,3] [] Required := by
  refine advance 6 8 ?_ step113128
  decide +kernel

theorem step28262 : Forces 13 101 9 [1,5,0,7,0,0,8,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60559⟩, True.intro⟩, step60560⟩, step60561⟩, True.intro⟩, True.intro⟩, step60562⟩, True.intro⟩, step60563⟩, True.intro⟩
  decide +kernel

theorem step28263 : Forces 13 101 9 [1,5,0,7,0,0,0,2,8,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step60564 : Forces 13 101 10 [1,5,0,7,0,0,0,2,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step60565 : Forces 13 101 10 [1,5,9,7,0,0,0,2,0,4,8,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step60566 : Forces 13 101 10 [1,5,0,7,9,0,0,2,0,4,8,3] [] Required := by
  refine priced 10 [(1,p 0xc989415448314418834518828c2)] ?_
  decide +kernel

theorem step113129 : Forces 13 101 11 [1,5,0,7,0,9,0,2,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113130 : Forces 13 101 11 [1,5,10,7,0,9,0,2,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step358070 : Forces 13 101 14 [1,5,0,7,10,9,0,2,0,4,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step358071 : Forces 13 101 14 [1,5,13,7,10,9,0,2,0,4,8,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step358072 : Forces 13 101 14 [1,5,0,7,10,9,13,2,0,4,8,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step358073 : Forces 13 101 14 [1,5,0,7,10,9,0,2,13,4,8,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step268622 : Forces 13 101 13 [1,5,0,7,10,9,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step358070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358072⟩, True.intro⟩, step358073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180778 : Forces 13 101 12 [1,5,0,7,10,9,0,2,0,4,8,3] [] Required := by
  refine advance 9 11 ?_ step268622
  decide +kernel

theorem step113131 : Forces 13 101 11 [1,5,0,7,10,9,0,2,0,4,8,3] [] Required := by
  refine advance 10 12 ?_ step180778
  decide +kernel

theorem step113132 : Forces 13 101 11 [1,5,0,7,0,9,10,2,0,4,8,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step113133 : Forces 13 101 11 [1,5,0,7,0,9,0,2,10,4,8,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60567 : Forces 13 101 10 [1,5,0,7,0,9,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step113129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113130⟩, True.intro⟩, step113131⟩, True.intro⟩, step113132⟩, True.intro⟩, step113133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60568 : Forces 13 101 10 [1,5,0,7,0,0,9,2,0,4,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60569 : Forces 13 101 10 [1,5,0,7,0,0,0,2,9,4,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step28264 : Forces 13 101 9 [1,5,0,7,0,0,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step60564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60565⟩, True.intro⟩, step60566⟩, step60567⟩, step60568⟩, True.intro⟩, step60569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12950 : Forces 13 101 8 [1,5,0,7,0,0,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step28258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28259⟩, True.intro⟩, step28260⟩, step28261⟩, step28262⟩, True.intro⟩, step28263⟩, True.intro⟩, step28264⟩, True.intro⟩
  decide +kernel

theorem step28265 : Forces 13 101 9 [1,5,0,0,7,0,0,2,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60570 : Forces 13 101 10 [1,5,8,0,7,0,0,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step60571 : Forces 13 101 10 [1,5,8,9,7,0,0,2,0,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step113134 : Forces 13 101 11 [1,5,8,0,7,9,0,2,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step113135 : Forces 13 101 11 [1,5,8,10,7,9,0,2,0,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step113136 : Forces 13 101 11 [1,5,8,0,7,9,10,2,0,4,0,3] [] Required := by
  refine priced 10002 [(938,p 0x64c5a8a94940949c68a41842082102),(937,p 0x19316a2a52502527162106),(625,p 0xc98b5094a42108)] ?_
  decide +kernel

theorem step113137 : Forces 13 101 11 [1,5,8,0,7,9,0,2,10,4,0,3] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step113138 : Forces 13 101 11 [1,5,8,0,7,9,0,2,0,4,10,3] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step60572 : Forces 13 101 10 [1,5,8,0,7,9,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step113134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113135⟩, True.intro⟩, True.intro⟩, step113136⟩, True.intro⟩, step113137⟩, True.intro⟩, step113138⟩, True.intro⟩
  decide +kernel

theorem step60573 : Forces 13 101 10 [1,5,8,0,7,0,9,2,0,4,0,3] [] Required := by
  refine priced 9999 [(530,p 0x3262d464c4a0524e44831468a41852082902),(758,p 0x3262d454a4a04a4e44831458a41842082102),(227,p 0x64c5a8a9494111cc5162106),(606,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step60574 : Forces 13 101 10 [1,5,8,0,7,0,0,2,9,4,0,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step60575 : Forces 13 101 10 [1,5,8,0,7,0,0,2,0,4,9,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step28266 : Forces 13 101 9 [1,5,8,0,7,0,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60571⟩, True.intro⟩, step60572⟩, step60573⟩, True.intro⟩, step60574⟩, True.intro⟩, step60575⟩, True.intro⟩
  decide +kernel

theorem step28267 : Forces 13 101 9 [1,5,0,8,7,0,0,2,0,4,0,3] [] Required := by
  refine priced 9998 [(148,p 0x64c5a8c9894174c8314418834618830c2),(98,p 0x64c5a8c9894154c8314418834618830c2),(148,p 0x64c5a8c9894154c8314418834518828c2),(197,p 0x64c5a8c989415448314418834518828c2),(49,p 0x64c5a8c969415448314418834518828c2),(148,p 0x64c5a8c96941544831441882c518828c2),(197,p 0x64c5a8c96941544831431882c518828c2)] ?_
  decide +kernel

theorem step60576 : Forces 13 101 10 [1,5,0,0,7,8,0,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step60577 : Forces 13 101 10 [1,5,9,0,7,8,0,2,0,4,0,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step60578 : Forces 13 101 10 [1,5,0,9,7,8,0,2,0,4,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60579 : Forces 13 101 10 [1,5,0,0,7,8,9,2,0,4,0,3] [] Required := by
  refine priced 9998 [(270,p 0x19316a326250292712931134618830c2),(1081,p 0xc98b515292812938d24318818c2),(811,p 0x64c5a8992940b1c318818c2),(270,p 0xb5ac2108)] ?_
  decide +kernel

theorem step60580 : Forces 13 101 10 [1,5,0,0,7,8,0,2,9,4,0,3] [] Required := by
  refine collision 4 6 7 10 15 ?_
  decide +kernel

theorem step113139 : Forces 13 101 11 [1,5,0,0,7,8,0,2,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step113140 : Forces 13 101 11 [1,5,10,0,7,8,0,2,0,4,9,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step113141 : Forces 13 101 11 [1,5,0,10,7,8,0,2,0,4,9,3] [] Required := by
  refine priced 10005 [(312,p 0x64c4a0a92730839441c834618830c2),(313,p 0x64c4a0a92730839441c834518828c2),(313,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step113142 : Forces 13 101 11 [1,5,0,0,7,8,10,2,0,4,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step113143 : Forces 13 101 11 [1,5,0,0,7,8,0,2,10,4,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60581 : Forces 13 101 10 [1,5,0,0,7,8,0,2,0,4,9,3] [] Required := by
  refine splitGap ?_ step113139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113140⟩, step113141⟩, True.intro⟩, True.intro⟩, step113142⟩, True.intro⟩, step113143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28268 : Forces 13 101 9 [1,5,0,0,7,8,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60577⟩, step60578⟩, True.intro⟩, True.intro⟩, step60579⟩, True.intro⟩, step60580⟩, True.intro⟩, step60581⟩, True.intro⟩
  decide +kernel

theorem step60582 : Forces 13 101 10 [1,5,0,0,7,0,8,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180779 : Forces 13 101 12 [1,5,9,0,7,0,8,2,0,4,0,3] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step180780 : Forces 13 101 12 [1,5,9,11,7,0,8,2,0,4,0,3] [] Required := by
  refine priced 10002 [(588,p 0x3262d464a4a0524e4483143988),(294,p 0x3262d454a4a0524e4483143988),(589,p 0x19316a2a5250292722398a)] ?_
  decide +kernel

theorem step180781 : Forces 13 101 12 [1,5,9,0,7,11,8,2,0,4,0,3] [] Required := by
  refine priced 25 [(4,p 0x64c5a8a94940949c58a41842082102),(1,p 0x64c5a8a94940949c2108)] ?_
  decide +kernel

theorem step180782 : Forces 13 101 12 [1,5,9,0,7,0,8,2,11,4,0,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step180783 : Forces 13 101 12 [1,5,9,0,7,0,8,2,0,4,11,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step113144 : Forces 13 101 11 [1,5,9,0,7,0,8,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step180779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180780⟩, True.intro⟩, step180781⟩, True.intro⟩, True.intro⟩, step180782⟩, True.intro⟩, step180783⟩, True.intro⟩
  decide +kernel

theorem step60583 : Forces 13 101 10 [1,5,9,0,7,0,8,2,0,4,0,3] [] Required := by
  refine advance 6 8 ?_ step113144
  decide +kernel

theorem step60584 : Forces 13 101 10 [1,5,0,9,7,0,8,2,0,4,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e4c8314418834518828c2),(527,p 0x3262d464b4a04a4e44831439882c518828c2),(2105,p 0x5ad6)] ?_
  decide +kernel

theorem step60585 : Forces 13 101 10 [1,5,0,0,7,9,8,2,0,4,0,3] [] Required := by
  refine priced 9998 [(270,p 0x19316a326250292712931134618830c2),(1081,p 0xc98b515292812938d24318818c2),(811,p 0x64c5a8992940b1c318818c2),(270,p 0xb5ac2108)] ?_
  decide +kernel

theorem step60586 : Forces 13 101 10 [1,5,0,0,7,0,8,2,9,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step180784 : Forces 13 101 12 [1,5,0,0,7,0,8,2,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180785 : Forces 13 101 12 [1,5,11,0,7,0,8,2,0,4,9,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step180786 : Forces 13 101 12 [1,5,0,11,7,0,8,2,0,4,9,3] [] Required := by
  refine priced 11 [(1,p 0x64c4a05a4e44831439882c518828c2),(2,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step180787 : Forces 13 101 12 [1,5,0,0,7,11,8,2,0,4,9,3] [] Required := by
  refine priced 25 [(1,p 0x64c4a0624e292612929134518828c2),(5,p 0x992940b1c318818c2),(3,p 0x2108)] ?_
  decide +kernel

theorem step180788 : Forces 13 101 12 [1,5,0,0,7,0,8,2,11,4,9,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step113145 : Forces 13 101 11 [1,5,0,0,7,0,8,2,0,4,9,3] [] Required := by
  refine splitGap ?_ step180784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180785⟩, step180786⟩, True.intro⟩, step180787⟩, True.intro⟩, True.intro⟩, step180788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60587 : Forces 13 101 10 [1,5,0,0,7,0,8,2,0,4,9,3] [] Required := by
  refine advance 6 8 ?_ step113145
  decide +kernel

theorem step28269 : Forces 13 101 9 [1,5,0,0,7,0,8,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60583⟩, step60584⟩, True.intro⟩, step60585⟩, True.intro⟩, True.intro⟩, step60586⟩, True.intro⟩, step60587⟩, True.intro⟩
  decide +kernel

theorem step28270 : Forces 13 101 9 [1,5,0,0,7,0,0,2,8,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step60588 : Forces 13 101 10 [1,5,0,0,7,0,0,2,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60589 : Forces 13 101 10 [1,5,9,0,7,0,0,2,0,4,8,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step60590 : Forces 13 101 10 [1,5,0,9,7,0,0,2,0,4,8,3] [] Required := by
  refine priced 10 [(1,p 0xc989415448314418834518828c2)] ?_
  decide +kernel

theorem step113146 : Forces 13 101 11 [1,5,0,0,7,9,0,2,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step113147 : Forces 13 101 11 [1,5,10,0,7,9,0,2,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step358074 : Forces 13 101 14 [1,5,0,10,7,9,0,2,0,4,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step358075 : Forces 13 101 14 [1,5,13,10,7,9,0,2,0,4,8,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0a90730839441c8)] ?_
  decide +kernel

theorem step358076 : Forces 13 101 14 [1,5,0,10,7,9,13,2,0,4,8,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step358077 : Forces 13 101 14 [1,5,0,10,7,9,0,2,13,4,8,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step268623 : Forces 13 101 13 [1,5,0,10,7,9,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step358074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358076⟩, True.intro⟩, step358077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180789 : Forces 13 101 12 [1,5,0,10,7,9,0,2,0,4,8,3] [] Required := by
  refine advance 9 11 ?_ step268623
  decide +kernel

theorem step113148 : Forces 13 101 11 [1,5,0,10,7,9,0,2,0,4,8,3] [] Required := by
  refine advance 10 12 ?_ step180789
  decide +kernel

theorem step113149 : Forces 13 101 11 [1,5,0,0,7,9,10,2,0,4,8,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step113150 : Forces 13 101 11 [1,5,0,0,7,9,0,2,10,4,8,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60591 : Forces 13 101 10 [1,5,0,0,7,9,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step113146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113147⟩, step113148⟩, True.intro⟩, True.intro⟩, step113149⟩, True.intro⟩, step113150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60592 : Forces 13 101 10 [1,5,0,0,7,0,9,2,0,4,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60593 : Forces 13 101 10 [1,5,0,0,7,0,0,2,9,4,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step28271 : Forces 13 101 9 [1,5,0,0,7,0,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step60588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60589⟩, step60590⟩, True.intro⟩, step60591⟩, step60592⟩, True.intro⟩, step60593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12951 : Forces 13 101 8 [1,5,0,0,7,0,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step28265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28266⟩, step28267⟩, True.intro⟩, step28268⟩, step28269⟩, True.intro⟩, step28270⟩, True.intro⟩, step28271⟩, True.intro⟩
  decide +kernel

end Pure13L101
