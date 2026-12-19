import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5413 : Forces 13 101 7 [1,0,0,0,0,2,0,0,0,5,4,3] [6] Required := by
  refine priced 18 [(1,p 0x6594c939889e5962882),(1,p 0x6534c839879a4922082),(1,p 0x4d344739869638e1882)] ?_
  decide +kernel

theorem step5414 : Forces 13 101 7 [1,6,0,0,0,2,0,0,0,5,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5415 : Forces 13 101 7 [1,0,6,0,0,2,0,0,0,5,4,3] [] Required := by
  refine priced 10000 [(455,p 0x32ca641cc44d1883122082),(227,p 0x32ba241cc44d1883122082),(227,p 0x32aa241cc3cd1883122082),(227,p 0x329a241cc3cd10830e1882),(455,p 0x2a8a241cc34910830e1882),(454,p 0x2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step26892 : Forces 13 101 9 [1,0,0,6,0,2,0,0,0,5,4,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step26893 : Forces 13 101 9 [1,8,0,6,0,2,0,0,0,5,4,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step26894 : Forces 13 101 9 [1,0,8,6,0,2,0,0,0,5,4,3] [] Required := by
  refine priced 9998 [(192,p 0x1965930e62241481ca31a3082),(289,p 0x1965120e61e314818a3122082),(481,p 0x1955120e61e314818a3122082),(288,p 0x1955120e61a314818a3122082),(865,p 0x44f1ce60a1082)] ?_
  decide +kernel

theorem step26895 : Forces 13 101 9 [1,0,0,6,8,2,0,0,0,5,4,3] [] Required := by
  refine priced 40 [(1,p 0x1965120e61072873906922082),(2,p 0x1965120e60e72873906922082),(1,p 0x194d120e60e72873906922082),(3,p 0xaa278e730739438a1082),(2,p 0x9a278e730739438a1082),(3,p 0x4c842038a1082)] ?_
  decide +kernel

theorem step26896 : Forces 13 101 9 [1,0,0,6,0,2,8,0,0,5,4,3] [] Required := by
  refine priced 10004 [(429,p 0x1964a41c4a0c4482906922082),(285,p 0x194c941c420c3c72904922082),(429,p 0x194c841c420c3c72904922082),(286,p 0x194c841c420c3c62904922082),(571,p 0x842038a1082)] ?_
  decide +kernel

theorem step110856 : Forces 13 101 11 [1,0,0,6,0,2,0,8,0,5,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step355800 : Forces 13 101 14 [1,10,0,6,0,2,0,8,0,5,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step355801 : Forces 13 101 14 [1,10,13,6,0,2,0,8,0,5,4,3] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc3c62902946)] ?_
  decide +kernel

theorem step355802 : Forces 13 101 14 [1,10,0,6,13,2,0,8,0,5,4,3] [] Required := by
  refine priced 8 [(1,p 0x64c4a0890730839439c834418820c2)] ?_
  decide +kernel

theorem step407301 : Forces 13 101 15 [1,10,0,6,0,2,13,8,0,5,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step407302 : Forces 13 101 15 [1,10,14,6,0,2,13,8,0,5,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x1929281e3148),(1666,p 0x294a)] ?_
  decide +kernel

theorem step407303 : Forces 13 101 15 [1,10,0,6,14,2,13,8,0,5,4,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step407304 : Forces 13 101 15 [1,10,0,6,0,2,13,8,14,5,4,3] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step355803 : Forces 13 101 14 [1,10,0,6,0,2,13,8,0,5,4,3] [] Required := by
  refine splitGap ?_ step407301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407302⟩, True.intro⟩, step407303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355804 : Forces 13 101 14 [1,10,0,6,0,2,0,8,13,5,4,3] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step266054 : Forces 13 101 13 [1,10,0,6,0,2,0,8,0,5,4,3] [] Required := by
  refine splitGap ?_ step355800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355801⟩, True.intro⟩, step355802⟩, True.intro⟩, step355803⟩, True.intro⟩, step355804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178100 : Forces 13 101 12 [1,10,0,6,0,2,0,8,0,5,4,3] [] Required := by
  refine advance 9 12 ?_ step266054
  decide +kernel

theorem step110857 : Forces 13 101 11 [1,10,0,6,0,2,0,8,0,5,4,3] [] Required := by
  refine advance 0 2 ?_ step178100
  decide +kernel

theorem step110858 : Forces 13 101 11 [1,0,10,6,0,2,0,8,0,5,4,3] [] Required := by
  refine priced 10000 [(294,p 0xc98941324e622394818a3122082),(882,p 0xc96941120e61e314818a3122082),(295,p 0x5494a0890730d18a40e1882),(882,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step110859 : Forces 13 101 11 [1,0,0,6,10,2,0,8,0,5,4,3] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step110860 : Forces 13 101 11 [1,0,0,6,0,2,10,8,0,5,4,3] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step110861 : Forces 13 101 11 [1,0,0,6,0,2,0,8,10,5,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step58506 : Forces 13 101 10 [1,0,0,6,0,2,0,8,0,5,4,3] [] Required := by
  refine splitGap ?_ step110856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step110857⟩, step110858⟩, True.intro⟩, step110859⟩, True.intro⟩, step110860⟩, True.intro⟩, step110861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26897 : Forces 13 101 9 [1,0,0,6,0,2,0,8,0,5,4,3] [] Required := by
  refine advance 9 11 ?_ step58506
  decide +kernel

theorem step26898 : Forces 13 101 9 [1,0,0,6,0,2,0,0,8,5,4,3] [] Required := by
  refine priced 9997 [(45,p 0xcae59cc4c829079a3082),(128,p 0xcae59cc44829069a3082),(45,p 0xcaa51cc44729069a3082),(21,p 0xca241cc4472906922082),(12,p 0xca241cc4462904922082),(145,p 0xca241cc3c62904922082),(762,p 0xaa241cc3c62904922082),(21,p 0xaa241cc3c629048e1882),(157,p 0xaa241cc3c629038e1882),(20,p 0x9a241cc3c629038e1882),(140,p 0x8a241cc3c629038e1882),(66,p 0x22890730629438e1882),(140,p 0x2278e730629438e1882)] ?_
  decide +kernel

theorem step12283 : Forces 13 101 8 [1,0,0,6,0,2,0,0,0,5,4,3] [] Required := by
  refine splitGap ?_ step26892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26893⟩, step26894⟩, True.intro⟩, step26895⟩, True.intro⟩, step26896⟩, step26897⟩, step26898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5416 : Forces 13 101 7 [1,0,0,6,0,2,0,0,0,5,4,3] [] Required := by
  refine advance 10 12 ?_ step12283
  decide +kernel

theorem step5417 : Forces 13 101 7 [1,0,0,0,6,2,0,0,0,5,4,3] [] Required := by
  refine priced 9999 [(163,p 0x32ca241cc20e51e6962882),(131,p 0x32ba241cc20e51e58e1882),(588,p 0x32ba241cc20e51a58e1882),(131,p 0x329a241cc20e51a58e1882),(360,p 0x329a239cc1ce51a58e1882),(130,p 0x328a239cc1ce51a58e1882),(687,p 0x4d11ce71638a1082),(980,p 0x44739c38a1082)] ?_
  decide +kernel

theorem step5418 : Forces 13 101 7 [1,0,0,0,0,2,6,0,0,5,4,3] [] Required := by
  refine priced 10001 [(351,p 0x32c96838a41889e7922082),(88,p 0x32992838841879a4922082),(1140,p 0x32890838841879a48e1882),(175,p 0x2a890838841869248e1882),(1053,p 0x21081238a1082)] ?_
  decide +kernel

theorem step26899 : Forces 13 101 9 [1,0,0,0,0,2,0,6,0,5,4,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step26900 : Forces 13 101 9 [1,8,0,0,0,2,0,6,0,5,4,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step26901 : Forces 13 101 9 [1,0,8,0,0,2,0,6,0,5,4,3] [] Required := by
  refine priced 10000 [(714,p 0x1931282241cc44d1883122082),(1429,p 0x1525282241cc34b10830e1882)] ?_
  decide +kernel

theorem step110862 : Forces 13 101 11 [1,0,0,8,0,2,0,6,0,5,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step355805 : Forces 13 101 14 [1,10,0,8,0,2,0,6,0,5,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step407305 : Forces 13 101 15 [1,10,13,8,0,2,0,6,0,5,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step407306 : Forces 13 101 15 [1,10,13,8,14,2,0,6,0,5,4,3] [] Required := by
  refine collision 0 3 3 6 24 ?_
  decide +kernel

theorem step433568 : Forces 13 101 16 [1,10,13,8,0,2,14,6,0,5,4,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step433569 : Forces 13 101 16 [1,10,13,8,15,2,14,6,0,5,4,3] [] Required := by
  refine collision 1 4 4 7 31 ?_
  decide +kernel

theorem step433570 : Forces 13 101 16 [1,10,13,8,0,2,14,6,15,5,4,3] [] Required := by
  refine collision 0 3 8 11 24 ?_
  decide +kernel

theorem step407307 : Forces 13 101 15 [1,10,13,8,0,2,14,6,0,5,4,3] [] Required := by
  refine splitGap ?_ step433568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407308 : Forces 13 101 15 [1,10,13,8,0,2,0,6,14,5,4,3] [] Required := by
  refine collision 1 3 8 11 23 ?_
  decide +kernel

theorem step355806 : Forces 13 101 14 [1,10,13,8,0,2,0,6,0,5,4,3] [] Required := by
  refine splitGap ?_ step407305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407306⟩, True.intro⟩, step407307⟩, True.intro⟩, step407308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355807 : Forces 13 101 14 [1,10,0,8,13,2,0,6,0,5,4,3] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c834418820c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step407309 : Forces 13 101 15 [1,10,0,8,0,2,13,6,0,5,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step444975 : Forces 13 101 17 [1,10,14,8,0,2,13,6,0,5,4,3] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step444976 : Forces 13 101 17 [1,10,14,8,16,2,13,6,0,5,4,3] [] Required := by
  refine collision 1 3 3 5 24 ?_
  decide +kernel

theorem step444977 : Forces 13 101 17 [1,10,14,8,0,2,13,6,16,5,4,3] [] Required := by
  refine collision 0 3 8 11 25 ?_
  decide +kernel

theorem step433571 : Forces 13 101 16 [1,10,14,8,0,2,13,6,0,5,4,3] [] Required := by
  refine splitGap ?_ step444975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407310 : Forces 13 101 15 [1,10,14,8,0,2,13,6,0,5,4,3] [] Required := by
  refine advance 5 7 ?_ step433571
  decide +kernel

theorem step407311 : Forces 13 101 15 [1,10,0,8,14,2,13,6,0,5,4,3] [] Required := by
  refine priced 9 [(1,p 0x64c4a04a4e24418820c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step407312 : Forces 13 101 15 [1,10,0,8,0,2,13,6,14,5,4,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step355808 : Forces 13 101 14 [1,10,0,8,0,2,13,6,0,5,4,3] [] Required := by
  refine splitGap ?_ step407309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407310⟩, True.intro⟩, step407311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355809 : Forces 13 101 14 [1,10,0,8,0,2,0,6,13,5,4,3] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step266055 : Forces 13 101 13 [1,10,0,8,0,2,0,6,0,5,4,3] [] Required := by
  refine splitGap ?_ step355805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355806⟩, True.intro⟩, step355807⟩, True.intro⟩, step355808⟩, True.intro⟩, step355809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178101 : Forces 13 101 12 [1,10,0,8,0,2,0,6,0,5,4,3] [] Required := by
  refine advance 9 12 ?_ step266055
  decide +kernel

theorem step110863 : Forces 13 101 11 [1,10,0,8,0,2,0,6,0,5,4,3] [] Required := by
  refine advance 0 2 ?_ step178101
  decide +kernel

theorem step178102 : Forces 13 101 12 [1,0,10,8,0,2,0,6,0,5,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step178103 : Forces 13 101 12 [1,11,10,8,0,2,0,6,0,5,4,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step178104 : Forces 13 101 12 [1,0,10,8,11,2,0,6,0,5,4,3] [] Required := by
  refine priced 9997 [(45,p 0x64c4a0b96730939441c81ce31a3082),(128,p 0x3262505cb39841ca20e41a3082),(45,p 0x32625054a39841ca1ce41a3082),(21,p 0x32625044839841ca1ce4122082),(12,p 0x1931282241cc20e5122082),(145,p 0x1931282241cc1ce5122082),(160,p 0x1929282241cc1ce5122082),(602,p 0x1729282241cc1ce5122082),(178,p 0x1729282241cc1ce50e1882),(20,p 0x1725282241cc1ce50e1882),(140,p 0x2d292241cc1ce50e1882),(66,p 0x12949120e60e1882),(140,p 0x12948f1ce60e1882)] ?_
  decide +kernel

theorem step178105 : Forces 13 101 12 [1,0,10,8,0,2,11,6,0,5,4,3] [] Required := by
  refine priced 20 [(1,p 0x64c4a0624e2d2622414818a3122082),(5,p 0x4a5218a50a1082),(2,p 0xa1082)] ?_
  decide +kernel

theorem step178106 : Forces 13 101 12 [1,0,10,8,0,2,0,6,11,5,4,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step110864 : Forces 13 101 11 [1,0,10,8,0,2,0,6,0,5,4,3] [] Required := by
  refine splitGap ?_ step178102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step178103⟩, True.intro⟩, True.intro⟩, step178104⟩, True.intro⟩, step178105⟩, True.intro⟩, step178106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110865 : Forces 13 101 11 [1,0,0,8,10,2,0,6,0,5,4,3] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step110866 : Forces 13 101 11 [1,0,0,8,0,2,10,6,0,5,4,3] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step110867 : Forces 13 101 11 [1,0,0,8,0,2,0,6,10,5,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step58507 : Forces 13 101 10 [1,0,0,8,0,2,0,6,0,5,4,3] [] Required := by
  refine splitGap ?_ step110862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step110863⟩, step110864⟩, True.intro⟩, step110865⟩, True.intro⟩, step110866⟩, True.intro⟩, step110867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26902 : Forces 13 101 9 [1,0,0,8,0,2,0,6,0,5,4,3] [] Required := by
  refine advance 9 11 ?_ step58507
  decide +kernel

theorem step26903 : Forces 13 101 9 [1,0,0,0,8,2,0,6,0,5,4,3] [] Required := by
  refine priced 10 [(1,p 0x1931282649cc20e5226922082),(2,p 0x38a1082)] ?_
  decide +kernel

theorem step26904 : Forces 13 101 9 [1,0,0,0,0,2,8,6,0,5,4,3] [] Required := by
  refine priced 40 [(1,p 0x19312818938c498aa24922082),(2,p 0xc92940949c79a4922082),(10,p 0x94a469248a1082)] ?_
  decide +kernel

theorem step26905 : Forces 13 101 9 [1,0,0,0,0,2,0,6,8,5,4,3] [] Required := by
  refine priced 18 [(1,p 0x4c939889e5962882),(1,p 0x4c839879a4922082),(1,p 0x44739869638e1882)] ?_
  decide +kernel

theorem step12284 : Forces 13 101 8 [1,0,0,0,0,2,0,6,0,5,4,3] [] Required := by
  refine splitGap ?_ step26899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26900⟩, step26901⟩, step26902⟩, step26903⟩, True.intro⟩, step26904⟩, True.intro⟩, step26905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5419 : Forces 13 101 7 [1,0,0,0,0,2,0,6,0,5,4,3] [] Required := by
  refine advance 10 12 ?_ step12284
  decide +kernel

theorem step5420 : Forces 13 101 7 [1,0,0,0,0,2,0,0,6,5,4,3] [] Required := by
  refine priced 9997 [(45,p 0x195cb3989a279a3082),(128,p 0x195cb3988a269a3082),(45,p 0x1954a39889e69a3082),(21,p 0x1944839889e6922082),(12,p 0x1944839889a4922082),(145,p 0x1944839879a4922082),(762,p 0x1544839879a4922082),(21,p 0x1544839879a48e1882),(157,p 0x1544839879a38e1882),(20,p 0x1344839879a38e1882),(140,p 0x1144839879a38e1882),(66,p 0x1144839869238e1882),(140,p 0x113c739869238e1882)] ?_
  decide +kernel

theorem step2014 : Forces 13 101 6 [1,0,0,0,0,2,0,0,0,5,4,3] [] Required := by
  refine splitGap ?_ step5413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5414⟩, step5415⟩, step5416⟩, step5417⟩, True.intro⟩, step5418⟩, step5419⟩, step5420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125 : Forces 13 101 4 [1,0,0,0,0,0,2,0,0,0,0,0] [3] Required := by
  refine priced 18 [(1,p 0x1965965925072689e5962882),(1,p 0x1965965325072279a4922082),(1,p 0x196594d321071e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2015 : Forces 13 101 6 [1,3,0,0,0,0,2,0,0,0,0,0] [5] Required := by
  refine priced 18 [(1,p 0xcb2cb2c92839344f2c518828c2),(1,p 0xcb2cb299283913cd24418820c2),(1,p 0xcb2ca6990838f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step2016 : Forces 13 101 6 [1,3,5,0,0,0,2,0,0,0,0,0] [] Required := by
  refine priced 10 [(1,p 0x6596594c941c89e58a41842082102),(1,p 0x196595532507227962906)] ?_
  decide +kernel

theorem step2017 : Forces 13 101 6 [1,3,0,5,0,0,2,0,0,0,0,0] [] Required := by
  refine priced 9998 [(58,p 0x65965964b41c9a2414834518828c2),(58,p 0x65965964b41c9a241482c518828c2),(58,p 0x6596595ca41c9a241482c518828c2),(349,p 0x6596595ca41c8a239482c518828c2),(175,p 0x65965954941c89e394824418820c2),(349,p 0x65965754941c89e314824418820c2),(174,p 0x6596574c941c89e314824418820c2),(174,p 0x6596574c841c89e314824418820c2)] ?_
  decide +kernel

theorem step2018 : Forces 13 101 6 [1,3,0,0,5,0,2,0,0,0,0,0] [] Required := by
  refine priced 10000 [(727,p 0x6596595ca41c990628f2c518828c2),(182,p 0x6596594c941c890628d2c518828c2),(485,p 0x6596554c841c78e628b1c318818c2),(61,p 0x6596534c841c78c628b1c318818c2),(60,p 0x6595494a4318c1c318818c2),(182,p 0xcae5294),(1333,p 0x325ad6)] ?_
  decide +kernel

theorem step2019 : Forces 13 101 6 [1,3,0,0,0,5,2,0,0,0,0,0] [] Required := by
  refine priced 10005 [(148,p 0x65965964b41c520c4d13c718838c2),(350,p 0x65965954941c4a0c44f24418820c2),(732,p 0x6596594c941c420c3cd24418820c2),(31,p 0x6596554c841c420c3cb1c318818c2),(215,p 0x65965544841c420c3cb1c318818c2),(31,p 0x6595d544841c420c3c91c318818c2),(123,p 0x6595d344841c420c2c91c318818c2),(31,p 0xcb2ba68908388418294a1c318818c2)] ?_
  decide +kernel

theorem step2020 : Forces 13 101 6 [1,3,0,0,0,0,2,5,0,0,0,0] [] Required := by
  refine priced 10004 [(556,p 0x65965931281693934512c518828c2),(555,p 0x65965525281293913cb24418820c2),(556,p 0x32cb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step2021 : Forces 13 101 6 [1,3,0,0,0,0,2,0,5,0,0,0] [] Required := by
  refine priced 10002 [(476,p 0x65964c524b9483934cf2c518828c2),(476,p 0x65964c52499283913cd24418820c2),(477,p 0x65964c52499283913cb24418820c2),(476,p 0x64b5ac294a),(476,p 0x325ad6)] ?_
  decide +kernel

theorem step2022 : Forces 13 101 6 [1,3,0,0,0,0,2,0,0,5,0,0] [] Required := by
  refine priced 10001 [(24,p 0x659316a32c9883975513c718838c2),(725,p 0x659316a32b94839344f2c518828c2),(290,p 0x659316a3299283913cd24418820c2),(48,p 0x659316a2a89083913cb24418820c2),(145,p 0x659316a2a890838f3c91c318818c2),(217,p 0x659316a26890838f2c91c318818c2),(1280,p 0x325ad6)] ?_
  decide +kernel

theorem step5421 : Forces 13 101 7 [1,3,0,0,0,0,2,0,0,0,5,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2c92839344f2c518828c2),(1,p 0x64c62ccb299283913cd24418820c2),(1,p 0x64c62cca6990838f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step5422 : Forces 13 101 7 [1,3,6,0,0,0,2,0,0,0,5,0] [] Required := by
  refine priced 10 [(1,p 0x3263166594c941c89e58a41842082102),(1,p 0xc98c5995532507227962906)] ?_
  decide +kernel

theorem step5423 : Forces 13 101 7 [1,3,0,6,0,0,2,0,0,0,5,0] [] Required := by
  refine priced 10004 [(455,p 0x32631665964a41c9a241482c518828c2),(227,p 0x32631665954941c89e39482c518820c2),(227,p 0x32631665954941c89e394824418820c2),(455,p 0x3263166574c841c89a314824418820c2),(2727,p 0x6318)] ?_
  decide +kernel

theorem step5424 : Forces 13 101 7 [1,3,0,0,6,0,2,0,0,0,5,0] [] Required := by
  refine priced 9997 [(39,p 0x32631665964c41cb9462913c718838c2),(60,p 0x3263166595cb41c990628f2c518828c2),(670,p 0x3263166595ca41c890628f2c518828c2),(237,p 0x3263166594c941c88e628d24418820c2),(138,p 0x3263166574c841c78e628b1c318818c2),(335,p 0x3263165d34c841c78e62891c318818c2)] ?_
  decide +kernel

theorem step5425 : Forces 13 101 7 [1,3,0,0,0,6,2,0,0,0,5,0] [] Required := by
  refine priced 10002 [(77,p 0x32631665964c41c620c5d344818840c2),(77,p 0x32631665964b41c5a0c5513c718838c2),(154,p 0x3263166594c941c4a0c44d24418820c2),(769,p 0x3263166594c941c420c3cd24418820c2),(154,p 0x3263166574c941c420c3cd24418818c2),(384,p 0x19318b329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step5426 : Forces 13 101 7 [1,3,0,0,0,0,2,6,0,0,5,0] [] Required := by
  refine priced 10001 [(143,p 0x32631665931281893974d144718838c2),(571,p 0x3263166592d2816939344f2c518828c2),(286,p 0x32631665525281293913cb24418820c2),(286,p 0x64c62cb92948f2c91c318818c2)] ?_
  decide +kernel

theorem step5427 : Forces 13 101 7 [1,3,0,0,0,0,2,0,6,0,5,0] [] Required := by
  refine priced 10005 [(455,p 0x32631664c524b9683934cf2c518828c2),(909,p 0x32631664c52499283913cd24418820c2)] ?_
  decide +kernel

theorem step5428 : Forces 13 101 7 [1,3,0,0,0,0,2,0,0,6,5,0] [] Required := by
  refine priced 10000 [(435,p 0x326316318a32b96839344f2c518828c2),(217,p 0x326316318a32b94839144f2c518828c2),(435,p 0x326316318a3299283913cd24418820c2),(217,p 0x326316318a2a89083913cb24318818c2),(218,p 0x326316318a26890838f3491c318818c2)] ?_
  decide +kernel

theorem step12285 : Forces 13 101 8 [1,3,0,0,0,0,2,0,0,0,5,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step12286 : Forces 13 101 8 [1,3,7,0,0,0,2,0,0,0,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step12287 : Forces 13 101 8 [1,3,0,7,0,0,2,0,0,0,5,6] [] Required := by
  refine priced 10003 [(455,p 0x6595cb41c9a239482c518828c2),(151,p 0x65954a41c8a239482c518828c2),(455,p 0x6574c941c89e394824418820c2),(303,p 0x6574c941c89e294824418820c2)] ?_
  decide +kernel

theorem step26906 : Forces 13 101 9 [1,3,0,0,7,0,2,0,0,0,5,6] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step26907 : Forces 13 101 9 [1,3,8,0,7,0,2,0,0,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step26908 : Forces 13 101 9 [1,3,0,8,7,0,2,0,0,0,5,6] [] Required := by
  refine priced 10003 [(167,p 0x32cb2620e54931441883c718838c2),(333,p 0x32cb2520e4c831439882c518828c2),(167,p 0x32caa520e44831439882c518828c2),(333,p 0x32caa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step26909 : Forces 13 101 9 [1,3,0,0,7,8,2,0,0,0,5,6] [] Required := by
  refine priced 10003 [(510,p 0x32cb25a0e29061282913c718838c2),(157,p 0x195d3250710830b1c318818c2),(235,p 0xcaa890838b1c318818c2),(314,p 0xba689083891c318818c2),(235,p 0x174d121071218c6),(1059,p 0x2a4a52)] ?_
  decide +kernel

theorem step26910 : Forces 13 101 9 [1,3,0,0,7,0,2,8,0,0,5,6] [] Required := by
  refine priced 10000 [(849,p 0x32c96940a49c990628f2c518828c2),(94,p 0x32a92940949c88e628b24318818c2),(95,p 0x32a92940949c88e628b1c318818c2),(94,p 0x32992940949c88e628b1c318818c2),(377,p 0x1925290e630b1c318818c2),(95,p 0x1725290e63091c318818c2)] ?_
  decide +kernel

theorem step26911 : Forces 13 101 9 [1,3,0,0,7,0,2,0,8,0,5,6] [] Required := by
  refine priced 13 [(1,p 0x32629254a41c990628f2c518828c2),(1,p 0x325a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step26912 : Forces 13 101 9 [1,3,0,0,7,0,2,0,0,8,5,6] [] Required := by
  refine priced 10000 [(588,p 0x195cb41c990628f2c518828c2),(294,p 0x1954a41c890628f2c518828c2),(589,p 0x1544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step12288 : Forces 13 101 8 [1,3,0,0,7,0,2,0,0,0,5,6] [] Required := by
  refine splitGap ?_ step26906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26907⟩, step26908⟩, True.intro⟩, step26909⟩, True.intro⟩, step26910⟩, step26911⟩, step26912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12289 : Forces 13 101 8 [1,3,0,0,0,7,2,0,0,0,5,6] [] Required := by
  refine priced 10000 [(238,p 0x65964c41c620c4d13c718838c2),(794,p 0x6594c941c420c3cd24418820c2),(79,p 0x6574c841c420c3cd24318818c2),(159,p 0x6554c841c420c3cd24318818c2),(79,p 0x6554c841c420c3c91c318818c2),(159,p 0x5d344841c420c3491c318818c2)] ?_
  decide +kernel

theorem step12290 : Forces 13 101 8 [1,3,0,0,0,0,2,7,0,0,5,6] [] Required := by
  refine priced 10000 [(74,p 0x65931281893995513c718838c2),(25,p 0x65931281893974d134518828c2),(720,p 0x6592d2814939344f2c518828c2),(174,p 0x65525281293913cb24418820c2),(372,p 0xb92948f2c91c318818c2)] ?_
  decide +kernel

theorem step12291 : Forces 13 101 8 [1,3,0,0,0,0,2,0,7,0,5,6] [] Required := by
  refine priced 40 [(2,p 0x64c524b94839344f2c518828c2),(2,p 0x64c52499283913cd24418820c2),(1,p 0x64b52499283913cb24418820c2),(1,p 0x64b52499283913cb24318818c2)] ?_
  decide +kernel

theorem step26913 : Forces 13 101 9 [1,3,0,0,0,0,2,0,0,7,5,6] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step26914 : Forces 13 101 9 [1,3,8,0,0,0,2,0,0,7,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step26915 : Forces 13 101 9 [1,3,0,8,0,0,2,0,0,7,5,6] [] Required := by
  refine priced 10002 [(392,p 0x195cb41c9a239482c518828c2),(196,p 0x195ca41c8a239482c518828c2),(196,p 0x174c941c89e394824418820c2),(589,p 0x174c941c89e314824418820c2)] ?_
  decide +kernel

theorem step26916 : Forces 13 101 9 [1,3,0,0,8,0,2,0,0,7,5,6] [] Required := by
  refine priced 10000 [(833,p 0x195cb41c890628f2c518828c2),(834,p 0x1544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step26917 : Forces 13 101 9 [1,3,0,0,0,8,2,0,0,7,5,6] [] Required := by
  refine priced 10002 [(98,p 0x1964c41c620c5513c718838c2),(1177,p 0x194c941c420c3cd24418820c2),(98,p 0x174c941c420c3cb1c318818c2),(392,p 0x1344841c420c3cb1c318818c2),(294,p 0x4d12107162108)] ?_
  decide +kernel

theorem step26918 : Forces 13 101 9 [1,3,0,0,0,0,2,8,0,7,5,6] [] Required := by
  refine priced 9997 [(169,p 0x1931281893954512c518828c2),(678,p 0x192d2816939144f2c518828c2),(509,p 0x12948f2c91c318818c2),(339,p 0x25291e59218c6),(508,p 0x1e59218c6)] ?_
  decide +kernel

theorem step26919 : Forces 13 101 9 [1,3,0,0,0,0,2,0,8,7,5,6] [] Required := by
  refine priced 10003 [(278,p 0xc98839344f2c518828c2),(1111,p 0x99283913cd24418820c2),(278,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step12292 : Forces 13 101 8 [1,3,0,0,0,0,2,0,0,7,5,6] [] Required := by
  refine splitGap ?_ step26913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26914⟩, step26915⟩, step26916⟩, step26917⟩, True.intro⟩, step26918⟩, step26919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5429 : Forces 13 101 7 [1,3,0,0,0,0,2,0,0,0,5,6] [] Required := by
  refine splitGap ?_ step12285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12286⟩, step12287⟩, step12288⟩, step12289⟩, True.intro⟩, step12290⟩, step12291⟩, step12292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2023 : Forces 13 101 6 [1,3,0,0,0,0,2,0,0,0,5,0] [] Required := by
  refine splitGap ?_ step5421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5422⟩, step5423⟩, step5424⟩, step5425⟩, True.intro⟩, step5426⟩, step5427⟩, step5428⟩, True.intro⟩, step5429⟩
  decide +kernel

theorem step5430 : Forces 13 101 7 [1,3,0,0,0,0,2,0,0,0,0,5] [6] Required := by
  refine priced 18 [(1,p 0x32cb2c92839344f2c518828c2),(1,p 0x32cb299283913cd24418820c2),(1,p 0x32ca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step5431 : Forces 13 101 7 [1,3,6,0,0,0,2,0,0,0,0,5] [] Required := by
  refine priced 10 [(1,p 0x196594c941c89e58841842082102),(1,p 0x196554c941c89e58841842082102)] ?_
  decide +kernel

theorem step5432 : Forces 13 101 7 [1,3,0,6,0,0,2,0,0,0,0,5] [] Required := by
  refine priced 10000 [(667,p 0x196595ca41c9a239482c518828c2),(333,p 0x196574c941c89e394824418820c2),(333,p 0x196574c941c89e294824418820c2),(667,p 0x2e5294)] ?_
  decide +kernel

theorem step12293 : Forces 13 101 8 [1,3,0,0,6,0,2,0,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step12294 : Forces 13 101 8 [1,3,7,0,6,0,2,0,0,0,0,5] [] Required := by
  refine priced 10004 [(455,p 0xcb2caa520e44831478a41852082902),(909,p 0xcb2ba64a0e44731458a41842082102),(909,p 0x1955344841c398c),(909,p 0xbaa4a52)] ?_
  decide +kernel

theorem step12295 : Forces 13 101 8 [1,3,0,7,6,0,2,0,0,0,0,5] [] Required := by
  refine priced 10003 [(167,p 0xcb2cb2620e54931441883c718838c2),(333,p 0xcb2cb2520e4c831439882c518828c2),(167,p 0xcb2caa520e44831439882c518828c2),(333,p 0xcb2caa4a0e44831439882c518828c2),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step12296 : Forces 13 101 8 [1,3,0,0,6,7,2,0,0,0,0,5] [] Required := by
  refine priced 10002 [(494,p 0xcb2cb25a0e29061482913c718838c2),(247,p 0x32caa990838b1c318818c2),(370,p 0x32ca6990838b1c318818c2),(185,p 0xcb2990840b1c318818c2),(62,p 0x32aa642101c318818c2),(864,p 0xcaa4a52)] ?_
  decide +kernel

theorem step12297 : Forces 13 101 8 [1,3,0,0,6,0,2,7,0,0,0,5] [] Required := by
  refine priced 10001 [(909,p 0xcb2c96940a49c990628f2c518828c2),(455,p 0x6594c94a078e628b1c318818c2),(454,p 0x5ca52818c6)] ?_
  decide +kernel

theorem step12298 : Forces 13 101 8 [1,3,0,0,6,0,2,0,7,0,0,5] [] Required := by
  refine priced 9998 [(769,p 0xcb2629254a41c990628f2c518828c2),(385,p 0xcb262924c941c78e628b24318818c2),(384,p 0xcb252924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step12299 : Forces 13 101 8 [1,3,0,0,6,0,2,0,0,7,0,5] [] Required := by
  refine priced 10004 [(769,p 0xc98b5195ca41c990628f2c518828c2),(193,p 0xc98b51954a41c890628f2c518828c2),(384,p 0xc98b51544841c78e62891c318818c2),(192,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step26920 : Forces 13 101 9 [1,3,0,0,6,0,2,0,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step26921 : Forces 13 101 9 [1,3,8,0,6,0,2,0,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step26922 : Forces 13 101 9 [1,3,0,8,6,0,2,0,0,0,7,5] [] Required := by
  refine priced 10003 [(167,p 0x32cb2620e54931441883c718838c2),(333,p 0x32cb2520e4c831439882c518828c2),(167,p 0x32caa520e44831439882c518828c2),(333,p 0x32caa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step26923 : Forces 13 101 9 [1,3,0,0,6,8,2,0,0,0,7,5] [] Required := by
  refine priced 10003 [(510,p 0x32cb25a0e29061282913c718838c2),(157,p 0x195d3250710830b1c318818c2),(235,p 0xcaa890838b1c318818c2),(314,p 0xba689083891c318818c2),(235,p 0x174d121071218c6),(1059,p 0x2a4a52)] ?_
  decide +kernel

theorem step26924 : Forces 13 101 9 [1,3,0,0,6,0,2,8,0,0,7,5] [] Required := by
  refine priced 10000 [(849,p 0x32c96940a49c990628f2c518828c2),(94,p 0x32a92940949c88e628b24318818c2),(95,p 0x32a92940949c88e628b1c318818c2),(94,p 0x32992940949c88e628b1c318818c2),(377,p 0x1925290e630b1c318818c2),(95,p 0x1725290e63091c318818c2)] ?_
  decide +kernel

theorem step26925 : Forces 13 101 9 [1,3,0,0,6,0,2,0,8,0,7,5] [] Required := by
  refine priced 13 [(1,p 0x32629254a41c990628f2c518828c2),(1,p 0x325a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step58508 : Forces 13 101 10 [1,3,0,0,6,0,2,0,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step58509 : Forces 13 101 10 [1,3,9,0,6,0,2,0,0,8,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step58510 : Forces 13 101 10 [1,3,0,9,6,0,2,0,0,8,7,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step58511 : Forces 13 101 10 [1,3,0,0,6,9,2,0,0,8,7,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step58512 : Forces 13 101 10 [1,3,0,0,6,0,2,9,0,8,7,5] [] Required := by
  refine priced 10002 [(667,p 0xc96940b49c990628f2c518828c2),(222,p 0xc96940a49c890628f2c518828c2),(444,p 0x94a478e628b1c318818c2),(223,p 0x25290e63091c318818c2)] ?_
  decide +kernel

theorem step58513 : Forces 13 101 10 [1,3,0,0,6,0,2,0,9,8,7,5] [] Required := by
  refine priced 10000 [(833,p 0x5cb41c890628f2c518828c2),(834,p 0x44841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step26926 : Forces 13 101 9 [1,3,0,0,6,0,2,0,0,8,7,5] [] Required := by
  refine splitGap ?_ step58508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58509⟩, step58510⟩, True.intro⟩, step58511⟩, True.intro⟩, step58512⟩, step58513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12300 : Forces 13 101 8 [1,3,0,0,6,0,2,0,0,0,7,5] [] Required := by
  refine splitGap ?_ step26920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26921⟩, step26922⟩, True.intro⟩, step26923⟩, True.intro⟩, step26924⟩, step26925⟩, step26926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5433 : Forces 13 101 7 [1,3,0,0,6,0,2,0,0,0,0,5] [] Required := by
  refine splitGap ?_ step12293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12294⟩, step12295⟩, True.intro⟩, step12296⟩, True.intro⟩, step12297⟩, step12298⟩, step12299⟩, step12300⟩, True.intro⟩
  decide +kernel

theorem step5434 : Forces 13 101 7 [1,3,0,0,0,6,2,0,0,0,0,5] [] Required := by
  refine priced 9996 [(222,p 0x1965964c41c620c4d13c718838c2),(148,p 0x1965954a41c4a0c44f24418820c2),(519,p 0x196594c941c420c3cd24418820c2),(296,p 0x196554c941c420c3cb24418820c2),(296,p 0xcb2aa2420e3cb1c318818c2)] ?_
  decide +kernel

theorem step5435 : Forces 13 101 7 [1,3,0,0,0,0,2,6,0,0,0,5] [] Required := by
  refine priced 9999 [(36,p 0x1965931281893995d344818840c2),(73,p 0x1965931281893954d12c518828c2),(290,p 0x1965931281693934512c518828c2),(72,p 0x19659312816939344f2c518828c2),(54,p 0x19657292814939344b24418820c2),(852,p 0x1965525281293913cb24418820c2),(670,p 0x5ca528294a)] ?_
  decide +kernel

end Pure13L101
