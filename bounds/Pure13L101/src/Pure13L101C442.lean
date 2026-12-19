import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5934 : Forces 13 101 7 [1,0,0,0,0,4,0,2,0,5,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939889e5962882),(1,p 0x19316a324a504c839879a4922082),(1,p 0x19316a264a5044739869638e1882)] ?_
  decide +kernel

theorem step28232 : Forces 13 101 9 [1,6,0,0,0,4,0,2,0,5,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60496 : Forces 13 101 10 [1,6,8,0,0,4,0,2,0,5,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step60497 : Forces 13 101 10 [1,6,8,9,0,4,0,2,0,5,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step113064 : Forces 13 101 11 [1,6,8,0,9,4,0,2,0,5,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step113065 : Forces 13 101 11 [1,6,8,10,9,4,0,2,0,5,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step113066 : Forces 13 101 11 [1,6,8,0,9,4,10,2,0,5,0,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step113067 : Forces 13 101 11 [1,6,8,0,9,4,0,2,10,5,0,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step113068 : Forces 13 101 11 [1,6,8,0,9,4,0,2,0,5,10,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step60498 : Forces 13 101 10 [1,6,8,0,9,4,0,2,0,5,0,3] [] Required := by
  refine splitGap ?_ step113064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113065⟩, True.intro⟩, True.intro⟩, step113066⟩, True.intro⟩, step113067⟩, True.intro⟩, step113068⟩, True.intro⟩
  decide +kernel

theorem step60499 : Forces 13 101 10 [1,6,8,0,0,4,9,2,0,5,0,3] [] Required := by
  refine collision 0 3 5 8 15 ?_
  decide +kernel

theorem step60500 : Forces 13 101 10 [1,6,8,0,0,4,0,2,9,5,0,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step60501 : Forces 13 101 10 [1,6,8,0,0,4,0,2,0,5,9,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step28233 : Forces 13 101 9 [1,6,8,0,0,4,0,2,0,5,0,3] [] Required := by
  refine splitGap ?_ step60496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60497⟩, step60498⟩, True.intro⟩, step60499⟩, True.intro⟩, step60500⟩, True.intro⟩, step60501⟩, True.intro⟩
  decide +kernel

theorem step28234 : Forces 13 101 9 [1,6,0,8,0,4,0,2,0,5,0,3] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98941528e622414834518828c2),(1,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step60502 : Forces 13 101 10 [1,6,0,0,8,4,0,2,0,5,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step113069 : Forces 13 101 11 [1,6,9,0,8,4,0,2,0,5,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step113070 : Forces 13 101 11 [1,6,9,10,8,4,0,2,0,5,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step113071 : Forces 13 101 11 [1,6,9,0,8,4,10,2,0,5,0,3] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step113072 : Forces 13 101 11 [1,6,9,0,8,4,0,2,10,5,0,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step113073 : Forces 13 101 11 [1,6,9,0,8,4,0,2,0,5,10,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step60503 : Forces 13 101 10 [1,6,9,0,8,4,0,2,0,5,0,3] [] Required := by
  refine splitGap ?_ step113069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113070⟩, True.intro⟩, True.intro⟩, step113071⟩, True.intro⟩, step113072⟩, True.intro⟩, step113073⟩, True.intro⟩
  decide +kernel

theorem step60504 : Forces 13 101 10 [1,6,0,9,8,4,0,2,0,5,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60505 : Forces 13 101 10 [1,6,0,0,8,4,9,2,0,5,0,3] [] Required := by
  refine priced 9998 [(270,p 0x19316a326250292712931134618830c2),(1081,p 0xc98b515292812938d24318818c2),(811,p 0x64c5a8992940b1c318818c2),(270,p 0xb5ac2108)] ?_
  decide +kernel

theorem step60506 : Forces 13 101 10 [1,6,0,0,8,4,0,2,9,5,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step60507 : Forces 13 101 10 [1,6,0,0,8,4,0,2,0,5,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step28235 : Forces 13 101 9 [1,6,0,0,8,4,0,2,0,5,0,3] [] Required := by
  refine splitGap ?_ step60502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60503⟩, step60504⟩, True.intro⟩, True.intro⟩, step60505⟩, True.intro⟩, step60506⟩, True.intro⟩, step60507⟩, True.intro⟩
  decide +kernel

theorem step28236 : Forces 13 101 9 [1,6,0,0,0,4,8,2,0,5,0,3] [] Required := by
  refine priced 10002 [(383,p 0x64c5a8c98940b49c524c45134518828c2),(43,p 0x64c5a8c98940a49c524c44d2c418820c2),(595,p 0x3262d454a4a04a4e44d24418820c2),(766,p 0x19316a264a503491c318818c2),(766,p 0xb5ac2108)] ?_
  decide +kernel

theorem step28237 : Forces 13 101 9 [1,6,0,0,0,4,0,2,8,5,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60508 : Forces 13 101 10 [1,6,0,0,0,4,0,2,0,5,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60509 : Forces 13 101 10 [1,6,9,0,0,4,0,2,0,5,8,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step113074 : Forces 13 101 11 [1,6,0,9,0,4,0,2,0,5,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113075 : Forces 13 101 11 [1,6,10,9,0,4,0,2,0,5,8,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step113076 : Forces 13 101 11 [1,6,0,9,10,4,0,2,0,5,8,3] [] Required := by
  refine priced 10005 [(312,p 0x64c4a0a92730839441c834618830c2),(313,p 0x64c4a0a92730839441c834518828c2),(313,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step113077 : Forces 13 101 11 [1,6,0,9,0,4,10,2,0,5,8,3] [] Required := by
  refine collision 5 8 9 12 16 ?_
  decide +kernel

theorem step113078 : Forces 13 101 11 [1,6,0,9,0,4,0,2,10,5,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60510 : Forces 13 101 10 [1,6,0,9,0,4,0,2,0,5,8,3] [] Required := by
  refine splitGap ?_ step113074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113075⟩, True.intro⟩, step113076⟩, True.intro⟩, step113077⟩, True.intro⟩, step113078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60511 : Forces 13 101 10 [1,6,0,0,9,4,0,2,0,5,8,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step60512 : Forces 13 101 10 [1,6,0,0,0,4,9,2,0,5,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60513 : Forces 13 101 10 [1,6,0,0,0,4,0,2,9,5,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step28238 : Forces 13 101 9 [1,6,0,0,0,4,0,2,0,5,8,3] [] Required := by
  refine splitGap ?_ step60508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60509⟩, step60510⟩, step60511⟩, True.intro⟩, step60512⟩, True.intro⟩, step60513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12911 : Forces 13 101 8 [1,6,0,0,0,4,0,2,0,5,0,3] [] Required := by
  refine splitGap ?_ step28232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28233⟩, step28234⟩, step28235⟩, True.intro⟩, step28236⟩, True.intro⟩, step28237⟩, True.intro⟩, step28238⟩, True.intro⟩
  decide +kernel

theorem step5935 : Forces 13 101 7 [1,6,0,0,0,4,0,2,0,5,0,3] [] Required := by
  refine advance 0 2 ?_ step12911
  decide +kernel

theorem step5936 : Forces 13 101 7 [1,0,6,0,0,4,0,2,0,5,0,3] [] Required := by
  refine priced 10000 [(116,p 0xc98b51931282a51cc45118831a3082),(233,p 0xc98b51931282641cc44d1883162882),(232,p 0xc98b5192d282241cc44d1883122082),(698,p 0xc98b51529282241cc34b10830e1882),(698,p 0xc98b51525282241cc34b10830e1882)] ?_
  decide +kernel

theorem step5937 : Forces 13 101 7 [1,0,0,6,0,4,0,2,0,5,0,3] [] Required := by
  refine priced 16 [(1,p 0xc98b51931282a51cc4482906962882),(1,p 0xc98b51529282241cc3462904922082),(1,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5938 : Forces 13 101 7 [1,0,0,0,6,4,0,2,0,5,0,3] [] Required := by
  refine priced 50 [(3,p 0xc98b51931282a51cc24e52269a3082),(1,p 0xc98b5192d282241cc20e51a48e1882),(1,p 0xc98b51529282241cc1ce51a48e1882),(3,p 0x64b5a838a1082),(3,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step5939 : Forces 13 101 7 [1,0,0,0,0,4,6,2,0,5,0,3] [] Required := by
  refine priced 10006 [(179,p 0xc98b519312818938c498aa289e3882),(357,p 0xc98b519312814938a49889e6922082),(1071,p 0x3262d44c94a069638e1882),(357,p 0x62d625291238e1882)] ?_
  decide +kernel

theorem step5940 : Forces 13 101 7 [1,0,0,0,0,4,0,2,6,5,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c939889e5962882),(1,p 0x64c5a862d24c839879a4922082),(1,p 0x3262d444739869638e1882)] ?_
  decide +kernel

theorem step12912 : Forces 13 101 8 [1,0,0,0,0,4,0,2,0,5,6,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step113079 : Forces 13 101 11 [1,7,0,0,0,4,0,2,0,5,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step268574 : Forces 13 101 13 [1,7,10,0,0,4,0,2,0,5,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step358026 : Forces 13 101 14 [1,7,10,12,0,4,0,2,0,5,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step358027 : Forces 13 101 14 [1,7,10,12,13,4,0,2,0,5,6,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step358028 : Forces 13 101 14 [1,7,10,12,0,4,13,2,0,5,6,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step358029 : Forces 13 101 14 [1,7,10,12,0,4,0,2,13,5,6,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step268575 : Forces 13 101 13 [1,7,10,12,0,4,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step358026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358027⟩, True.intro⟩, step358028⟩, True.intro⟩, step358029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358030 : Forces 13 101 14 [1,7,10,0,12,4,0,2,0,5,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step433990 : Forces 13 101 16 [1,7,10,13,12,4,0,2,0,5,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step433991 : Forces 13 101 16 [1,7,10,13,12,4,15,2,0,5,6,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step433992 : Forces 13 101 16 [1,7,10,13,12,4,0,2,15,5,6,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step408396 : Forces 13 101 15 [1,7,10,13,12,4,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step433990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433991⟩, True.intro⟩, step433992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358031 : Forces 13 101 14 [1,7,10,13,12,4,0,2,0,5,6,3] [] Required := by
  refine advance 9 12 ?_ step408396
  decide +kernel

theorem step358032 : Forces 13 101 14 [1,7,10,0,12,4,13,2,0,5,6,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step358033 : Forces 13 101 14 [1,7,10,0,12,4,0,2,13,5,6,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step268576 : Forces 13 101 13 [1,7,10,0,12,4,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step358030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358031⟩, True.intro⟩, True.intro⟩, step358032⟩, True.intro⟩, step358033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268577 : Forces 13 101 13 [1,7,10,0,0,4,12,2,0,5,6,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step268578 : Forces 13 101 13 [1,7,10,0,0,4,0,2,12,5,6,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step180698 : Forces 13 101 12 [1,7,10,0,0,4,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step268574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268575⟩, step268576⟩, True.intro⟩, step268577⟩, True.intro⟩, step268578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113080 : Forces 13 101 11 [1,7,10,0,0,4,0,2,0,5,6,3] [] Required := by
  refine advance 9 11 ?_ step180698
  decide +kernel

theorem step268579 : Forces 13 101 13 [1,7,0,10,0,4,0,2,0,5,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step358034 : Forces 13 101 14 [1,7,12,10,0,4,0,2,0,5,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step433993 : Forces 13 101 16 [1,7,12,10,13,4,0,2,0,5,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step433994 : Forces 13 101 16 [1,7,12,10,13,4,15,2,0,5,6,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step433995 : Forces 13 101 16 [1,7,12,10,13,4,0,2,15,5,6,3] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step408397 : Forces 13 101 15 [1,7,12,10,13,4,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step433993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433994⟩, True.intro⟩, step433995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358035 : Forces 13 101 14 [1,7,12,10,13,4,0,2,0,5,6,3] [] Required := by
  refine advance 9 12 ?_ step408397
  decide +kernel

theorem step358036 : Forces 13 101 14 [1,7,12,10,0,4,13,2,0,5,6,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step358037 : Forces 13 101 14 [1,7,12,10,0,4,0,2,13,5,6,3] [] Required := by
  refine collision 1 4 7 12 29 ?_
  decide +kernel

theorem step268580 : Forces 13 101 13 [1,7,12,10,0,4,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step358034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358035⟩, True.intro⟩, step358036⟩, True.intro⟩, step358037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358038 : Forces 13 101 14 [1,7,0,10,12,4,0,2,0,5,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step433996 : Forces 13 101 16 [1,7,13,10,12,4,0,2,0,5,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step433997 : Forces 13 101 16 [1,7,13,10,12,4,15,2,0,5,6,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step433998 : Forces 13 101 16 [1,7,13,10,12,4,0,2,15,5,6,3] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step408398 : Forces 13 101 15 [1,7,13,10,12,4,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step433996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433997⟩, True.intro⟩, step433998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358039 : Forces 13 101 14 [1,7,13,10,12,4,0,2,0,5,6,3] [] Required := by
  refine advance 9 12 ?_ step408398
  decide +kernel

theorem step358040 : Forces 13 101 14 [1,7,0,10,12,4,13,2,0,5,6,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step358041 : Forces 13 101 14 [1,7,0,10,12,4,0,2,13,5,6,3] [] Required := by
  refine collision 3 6 7 11 26 ?_
  decide +kernel

theorem step268581 : Forces 13 101 13 [1,7,0,10,12,4,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step358038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358040⟩, True.intro⟩, step358041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268582 : Forces 13 101 13 [1,7,0,10,0,4,12,2,0,5,6,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step268583 : Forces 13 101 13 [1,7,0,10,0,4,0,2,12,5,6,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step180699 : Forces 13 101 12 [1,7,0,10,0,4,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step268579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268580⟩, True.intro⟩, step268581⟩, True.intro⟩, step268582⟩, True.intro⟩, step268583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113081 : Forces 13 101 11 [1,7,0,10,0,4,0,2,0,5,6,3] [] Required := by
  refine advance 9 11 ?_ step180699
  decide +kernel

theorem step113082 : Forces 13 101 11 [1,7,0,0,10,4,0,2,0,5,6,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step113083 : Forces 13 101 11 [1,7,0,0,0,4,10,2,0,5,6,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step113084 : Forces 13 101 11 [1,7,0,0,0,4,0,2,10,5,6,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60514 : Forces 13 101 10 [1,7,0,0,0,4,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step113079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113080⟩, step113081⟩, step113082⟩, True.intro⟩, step113083⟩, True.intro⟩, step113084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28239 : Forces 13 101 9 [1,7,0,0,0,4,0,2,0,5,6,3] [] Required := by
  refine advance 10 12 ?_ step60514
  decide +kernel

theorem step12913 : Forces 13 101 8 [1,7,0,0,0,4,0,2,0,5,6,3] [] Required := by
  refine advance 0 2 ?_ step28239
  decide +kernel

theorem step12914 : Forces 13 101 8 [1,0,7,0,0,4,0,2,0,5,6,3] [] Required := by
  refine priced 10 [(1,p 0x1931282241cc44d1883122082),(1,p 0x1325282241cc34910830e1882)] ?_
  decide +kernel

theorem step28240 : Forces 13 101 9 [1,0,0,7,0,4,0,2,0,5,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step28241 : Forces 13 101 9 [1,8,0,7,0,4,0,2,0,5,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step28242 : Forces 13 101 9 [1,0,8,7,0,4,0,2,0,5,6,3] [] Required := by
  refine priced 10001 [(109,p 0xc98941930e622414820a31a3082),(383,p 0xc98941524e622314818a3122082),(1011,p 0xa94941120e61a314814a3122082),(136,p 0x2241cc14a50e1882)] ?_
  decide +kernel

theorem step28243 : Forces 13 101 9 [1,0,0,7,8,4,0,2,0,5,6,3] [] Required := by
  refine priced 10000 [(118,p 0xc98941524e610728839069a3082),(706,p 0xc98941524e61072883906962882),(117,p 0xc98941120e61072883906962882),(353,p 0x38a1082)] ?_
  decide +kernel

theorem step28244 : Forces 13 101 9 [1,0,0,7,0,4,8,2,0,5,6,3] [] Required := by
  refine collision 5 8 9 12 14 ?_
  decide +kernel

theorem step28245 : Forces 13 101 9 [1,0,0,7,0,4,0,2,8,5,6,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step12915 : Forces 13 101 8 [1,0,0,7,0,4,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step28240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28241⟩, step28242⟩, True.intro⟩, step28243⟩, True.intro⟩, step28244⟩, True.intro⟩, step28245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12916 : Forces 13 101 8 [1,0,0,0,7,4,0,2,0,5,6,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step12917 : Forces 13 101 8 [1,0,0,0,0,4,7,2,0,5,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12918 : Forces 13 101 8 [1,0,0,0,0,4,0,2,7,5,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step5941 : Forces 13 101 7 [1,0,0,0,0,4,0,2,0,5,6,3] [] Required := by
  refine splitGap ?_ step12912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12913⟩, step12914⟩, step12915⟩, step12916⟩, True.intro⟩, step12917⟩, True.intro⟩, step12918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2271 : Forces 13 101 6 [1,0,0,0,0,4,0,2,0,5,0,3] [] Required := by
  refine splitGap ?_ step5934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5935⟩, step5936⟩, step5937⟩, step5938⟩, True.intro⟩, step5939⟩, True.intro⟩, step5940⟩, True.intro⟩, step5941⟩, True.intro⟩
  decide +kernel

theorem step5942 : Forces 13 101 7 [1,0,0,0,0,4,0,2,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

end Pure13L101
