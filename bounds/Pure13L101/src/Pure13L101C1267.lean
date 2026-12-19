import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16898 : Forces 13 101 8 [1,0,0,0,0,3,0,0,0,5,4,2] [7] Required := by
  refine priced 18 [(1,p 0x6594c939889e5962882),(1,p 0x6534c839879a4922082),(1,p 0x4d344739869638e1882)] ?_
  decide +kernel

theorem step16899 : Forces 13 101 8 [1,7,0,0,0,3,0,0,0,5,4,2] [] Required := by
  refine priced 10 [(1,p 0x32ca241cc3cd2c418820c2),(2,p 0x4d13c739869218c6),(1,p 0x111ce71218c6)] ?_
  decide +kernel

theorem step37642 : Forces 13 101 9 [1,0,7,0,0,3,0,0,0,5,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step37643 : Forces 13 101 9 [1,8,7,0,0,3,0,0,0,5,4,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step37644 : Forces 13 101 9 [1,0,7,8,0,3,0,0,0,5,4,2] [] Required := by
  refine priced 9998 [(270,p 0x1965524e622394818a3122082),(1081,p 0x1955120e61e314818a3122082),(541,p 0x1344f1ce60a1082),(405,p 0x44f1ce60a1082),(676,p 0x4210)] ?_
  decide +kernel

theorem step37645 : Forces 13 101 9 [1,0,7,0,8,3,0,0,0,5,4,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step37646 : Forces 13 101 9 [1,0,7,0,0,3,8,0,0,5,4,2] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step139628 : Forces 13 101 11 [1,0,7,0,0,3,0,8,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step139629 : Forces 13 101 11 [1,10,7,0,0,3,0,8,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step309798 : Forces 13 101 13 [1,0,7,10,0,3,0,8,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step309799 : Forces 13 101 13 [1,12,7,10,0,3,0,8,0,5,4,2] [] Required := by
  refine priced 8 [(1,p 0x192d282241cc3c62902946),(1,p 0x4a523c7398314a),(1,p 0x39ce)] ?_
  decide +kernel

theorem step309800 : Forces 13 101 13 [1,0,7,10,12,3,0,8,0,5,4,2] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc1ce5122082)] ?_
  decide +kernel

theorem step381487 : Forces 13 101 14 [1,0,7,10,0,3,12,8,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step381488 : Forces 13 101 14 [1,13,7,10,0,3,12,8,0,5,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step381489 : Forces 13 101 14 [1,0,7,10,13,3,12,8,0,5,4,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step381490 : Forces 13 101 14 [1,0,7,10,0,3,12,8,13,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step309801 : Forces 13 101 13 [1,0,7,10,0,3,12,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step381487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step381488⟩, True.intro⟩, True.intro⟩, step381489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309802 : Forces 13 101 13 [1,0,7,10,0,3,0,8,12,5,4,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step216920 : Forces 13 101 12 [1,0,7,10,0,3,0,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step309798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step309799⟩, True.intro⟩, True.intro⟩, step309800⟩, True.intro⟩, step309801⟩, True.intro⟩, step309802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139630 : Forces 13 101 11 [1,0,7,10,0,3,0,8,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step216920
  decide +kernel

theorem step139631 : Forces 13 101 11 [1,0,7,0,10,3,0,8,0,5,4,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e60e728d14830e1882),(1666,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step139632 : Forces 13 101 11 [1,0,7,0,0,3,10,8,0,5,4,2] [] Required := by
  refine priced 10002 [(625,p 0xc98940a49c4a4c44f1883122082),(938,p 0x525234910830e1882),(1250,p 0x4a5234910830a1082)] ?_
  decide +kernel

theorem step139633 : Forces 13 101 11 [1,0,7,0,0,3,0,8,10,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step79228 : Forces 13 101 10 [1,0,7,0,0,3,0,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step139628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139629⟩, True.intro⟩, step139630⟩, step139631⟩, True.intro⟩, step139632⟩, True.intro⟩, step139633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37647 : Forces 13 101 9 [1,0,7,0,0,3,0,8,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step79228
  decide +kernel

theorem step37648 : Forces 13 101 9 [1,0,7,0,0,3,0,0,8,5,4,2] [] Required := by
  refine priced 10001 [(143,p 0xcaa51cc44f1c83122082),(571,p 0xaa641cc3cd1883122082),(572,p 0xaa241cc3cd10830e1882),(285,p 0xa9e39cc34910830e1882),(572,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step16900 : Forces 13 101 8 [1,0,7,0,0,3,0,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step37642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37643⟩, True.intro⟩, step37644⟩, step37645⟩, True.intro⟩, step37646⟩, step37647⟩, step37648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37649 : Forces 13 101 9 [1,0,0,7,0,3,0,0,0,5,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step37650 : Forces 13 101 9 [1,8,0,7,0,3,0,0,0,5,4,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step37651 : Forces 13 101 9 [1,0,8,7,0,3,0,0,0,5,4,2] [] Required := by
  refine priced 9998 [(270,p 0x1965524e622394818a3122082),(1081,p 0x1955120e61e314818a3122082),(541,p 0x1344f1ce60a1082),(405,p 0x44f1ce60a1082),(676,p 0x4210)] ?_
  decide +kernel

theorem step37652 : Forces 13 101 9 [1,0,0,7,8,3,0,0,0,5,4,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step37653 : Forces 13 101 9 [1,0,0,7,0,3,8,0,0,5,4,2] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step139634 : Forces 13 101 11 [1,0,0,7,0,3,0,8,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step139635 : Forces 13 101 11 [1,10,0,7,0,3,0,8,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step309803 : Forces 13 101 13 [1,0,10,7,0,3,0,8,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step309804 : Forces 13 101 13 [1,12,10,7,0,3,0,8,0,5,4,2] [] Required := by
  refine priced 9998 [(769,p 0x192d282241cc3c62903146),(769,p 0x1929282241cc3c62902946),(2308,p 0x39ce)] ?_
  decide +kernel

theorem step309805 : Forces 13 101 13 [1,0,10,7,12,3,0,8,0,5,4,2] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc1ce5122082)] ?_
  decide +kernel

theorem step381491 : Forces 13 101 14 [1,0,10,7,0,3,12,8,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step381492 : Forces 13 101 14 [1,13,10,7,0,3,12,8,0,5,4,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step381493 : Forces 13 101 14 [1,0,10,7,13,3,12,8,0,5,4,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step381494 : Forces 13 101 14 [1,0,10,7,0,3,12,8,13,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step309806 : Forces 13 101 13 [1,0,10,7,0,3,12,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step381491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step381492⟩, True.intro⟩, True.intro⟩, step381493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309807 : Forces 13 101 13 [1,0,10,7,0,3,0,8,12,5,4,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step216921 : Forces 13 101 12 [1,0,10,7,0,3,0,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step309803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step309804⟩, True.intro⟩, True.intro⟩, step309805⟩, True.intro⟩, step309806⟩, True.intro⟩, step309807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139636 : Forces 13 101 11 [1,0,10,7,0,3,0,8,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step216921
  decide +kernel

theorem step139637 : Forces 13 101 11 [1,0,0,7,10,3,0,8,0,5,4,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98941120e61072873906922082),(1111,p 0x4a523c739838a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step139638 : Forces 13 101 11 [1,0,0,7,0,3,10,8,0,5,4,2] [] Required := by
  refine priced 10003 [(667,p 0xc98940a49c4a4c4472906922082),(1333,p 0x525234529048a1082),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step139639 : Forces 13 101 11 [1,0,0,7,0,3,0,8,10,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step79229 : Forces 13 101 10 [1,0,0,7,0,3,0,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step139634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139635⟩, step139636⟩, True.intro⟩, step139637⟩, True.intro⟩, step139638⟩, True.intro⟩, step139639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37654 : Forces 13 101 9 [1,0,0,7,0,3,0,8,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step79229
  decide +kernel

theorem step37655 : Forces 13 101 9 [1,0,0,7,0,3,0,0,8,5,4,2] [] Required := by
  refine priced 10000 [(625,p 0xca649cc3c72904922082),(313,p 0x9a641cc3c62904922082),(312,p 0x9a241cc3c629048e1882),(781,p 0x99e39cc34629048e1882)] ?_
  decide +kernel

theorem step16901 : Forces 13 101 8 [1,0,0,7,0,3,0,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step37649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37650⟩, step37651⟩, True.intro⟩, step37652⟩, True.intro⟩, step37653⟩, step37654⟩, step37655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16902 : Forces 13 101 8 [1,0,0,0,7,3,0,0,0,5,4,2] [] Required := by
  refine priced 10001 [(357,p 0x32ca641cc20e51e6962882),(804,p 0x32aa241cc20e51a58e1882),(89,p 0x2a8a239cc1ce51638e1882),(89,p 0x2689e39cc1ce51638a1082),(1697,p 0x4d11ce71238a1082)] ?_
  decide +kernel

theorem step16903 : Forces 13 101 8 [1,0,0,0,0,3,7,0,0,5,4,2] [] Required := by
  refine priced 10000 [(1818,p 0x32990838841879a48e1882),(455,p 0x26890838841869248a1082),(454,p 0x4d121071238a1082),(455,p 0x21081238a1082),(909,p 0x1218c6)] ?_
  decide +kernel

theorem step37656 : Forces 13 101 9 [1,0,0,0,0,3,0,7,0,5,4,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step37657 : Forces 13 101 9 [1,8,0,0,0,3,0,7,0,5,4,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step139640 : Forces 13 101 11 [1,0,8,0,0,3,0,7,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step139641 : Forces 13 101 11 [1,10,8,0,0,3,0,7,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step309808 : Forces 13 101 13 [1,0,8,10,0,3,0,7,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step420760 : Forces 13 101 15 [1,12,8,10,0,3,0,7,0,5,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step420761 : Forces 13 101 15 [1,12,8,10,14,3,0,7,0,5,4,2] [] Required := by
  refine priced 7 [(1,p 0x325a5044839839ca)] ?_
  decide +kernel

theorem step420762 : Forces 13 101 15 [1,12,8,10,0,3,14,7,0,5,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step420763 : Forces 13 101 15 [1,12,8,10,0,3,0,7,14,5,4,2] [] Required := by
  refine collision 1 4 7 11 30 ?_
  decide +kernel

theorem step381495 : Forces 13 101 14 [1,12,8,10,0,3,0,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step420760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420761⟩, True.intro⟩, step420762⟩, True.intro⟩, step420763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309809 : Forces 13 101 13 [1,12,8,10,0,3,0,7,0,5,4,2] [] Required := by
  refine advance 0 2 ?_ step381495
  decide +kernel

theorem step309810 : Forces 13 101 13 [1,0,8,10,12,3,0,7,0,5,4,2] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc20e5122082)] ?_
  decide +kernel

theorem step381496 : Forces 13 101 14 [1,0,8,10,0,3,12,7,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step381497 : Forces 13 101 14 [1,13,8,10,0,3,12,7,0,5,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step381498 : Forces 13 101 14 [1,0,8,10,13,3,12,7,0,5,4,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262502527122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step381499 : Forces 13 101 14 [1,0,8,10,0,3,12,7,13,5,4,2] [] Required := by
  refine collision 5 8 8 11 22 ?_
  decide +kernel

theorem step309811 : Forces 13 101 13 [1,0,8,10,0,3,12,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step381496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step381497⟩, True.intro⟩, True.intro⟩, step381498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309812 : Forces 13 101 13 [1,0,8,10,0,3,0,7,12,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step216922 : Forces 13 101 12 [1,0,8,10,0,3,0,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step309808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step309809⟩, True.intro⟩, True.intro⟩, step309810⟩, True.intro⟩, step309811⟩, True.intro⟩, step309812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139642 : Forces 13 101 11 [1,0,8,10,0,3,0,7,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step216922
  decide +kernel

theorem step139643 : Forces 13 101 11 [1,0,8,0,10,3,0,7,0,5,4,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e60e728d14830e1882),(1666,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step139644 : Forces 13 101 11 [1,0,8,0,0,3,10,7,0,5,4,2] [] Required := by
  refine priced 10002 [(625,p 0xc98940a49c4a4c44f1883122082),(938,p 0x525234910830e1882),(1250,p 0x4a5234910830a1082)] ?_
  decide +kernel

theorem step139645 : Forces 13 101 11 [1,0,8,0,0,3,0,7,10,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step79230 : Forces 13 101 10 [1,0,8,0,0,3,0,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step139640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139641⟩, True.intro⟩, step139642⟩, step139643⟩, True.intro⟩, step139644⟩, True.intro⟩, step139645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37658 : Forces 13 101 9 [1,0,8,0,0,3,0,7,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step79230
  decide +kernel

theorem step139646 : Forces 13 101 11 [1,0,0,8,0,3,0,7,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step139647 : Forces 13 101 11 [1,10,0,8,0,3,0,7,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step309813 : Forces 13 101 13 [1,0,10,8,0,3,0,7,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step420764 : Forces 13 101 15 [1,12,10,8,0,3,0,7,0,5,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step420765 : Forces 13 101 15 [1,12,10,8,14,3,0,7,0,5,4,2] [] Required := by
  refine collision 1 3 3 5 22 ?_
  decide +kernel

theorem step439567 : Forces 13 101 16 [1,12,10,8,0,3,14,7,0,5,4,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step439568 : Forces 13 101 16 [1,12,10,8,15,3,14,7,0,5,4,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step439569 : Forces 13 101 16 [1,12,10,8,0,3,14,7,15,5,4,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step420766 : Forces 13 101 15 [1,12,10,8,0,3,14,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step439567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420767 : Forces 13 101 15 [1,12,10,8,0,3,0,7,14,5,4,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step381500 : Forces 13 101 14 [1,12,10,8,0,3,0,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step420764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420765⟩, True.intro⟩, step420766⟩, True.intro⟩, step420767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309814 : Forces 13 101 13 [1,12,10,8,0,3,0,7,0,5,4,2] [] Required := by
  refine advance 0 2 ?_ step381500
  decide +kernel

theorem step309815 : Forces 13 101 13 [1,0,10,8,12,3,0,7,0,5,4,2] [] Required := by
  refine priced 7 [(1,p 0x325a5044839841ca1ce4122082)] ?_
  decide +kernel

theorem step381501 : Forces 13 101 14 [1,0,10,8,0,3,12,7,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step447290 : Forces 13 101 17 [1,13,10,8,0,3,12,7,0,5,4,2] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step447291 : Forces 13 101 17 [1,13,10,8,16,3,12,7,0,5,4,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step447292 : Forces 13 101 17 [1,13,10,8,0,3,12,7,16,5,4,2] [] Required := by
  refine collision 0 4 7 11 32 ?_
  decide +kernel

theorem step439570 : Forces 13 101 16 [1,13,10,8,0,3,12,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step447290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420768 : Forces 13 101 15 [1,13,10,8,0,3,12,7,0,5,4,2] [] Required := by
  refine advance 5 7 ?_ step439570
  decide +kernel

theorem step381502 : Forces 13 101 14 [1,13,10,8,0,3,12,7,0,5,4,2] [] Required := by
  refine advance 0 2 ?_ step420768
  decide +kernel

theorem step381503 : Forces 13 101 14 [1,0,10,8,13,3,12,7,0,5,4,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262502527122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step381504 : Forces 13 101 14 [1,0,10,8,0,3,12,7,13,5,4,2] [] Required := by
  refine collision 5 8 8 11 22 ?_
  decide +kernel

theorem step309816 : Forces 13 101 13 [1,0,10,8,0,3,12,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step381501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step381502⟩, True.intro⟩, True.intro⟩, step381503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309817 : Forces 13 101 13 [1,0,10,8,0,3,0,7,12,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step216923 : Forces 13 101 12 [1,0,10,8,0,3,0,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step309813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step309814⟩, True.intro⟩, True.intro⟩, step309815⟩, True.intro⟩, step309816⟩, True.intro⟩, step309817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139648 : Forces 13 101 11 [1,0,10,8,0,3,0,7,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step216923
  decide +kernel

theorem step139649 : Forces 13 101 11 [1,0,0,8,10,3,0,7,0,5,4,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98941120e61072873906922082),(1111,p 0x4a523c739838a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step139650 : Forces 13 101 11 [1,0,0,8,0,3,10,7,0,5,4,2] [] Required := by
  refine priced 10003 [(667,p 0xc98940a49c4a4c4472906922082),(1333,p 0x525234529048a1082),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step139651 : Forces 13 101 11 [1,0,0,8,0,3,0,7,10,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step79231 : Forces 13 101 10 [1,0,0,8,0,3,0,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step139646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139647⟩, step139648⟩, True.intro⟩, step139649⟩, True.intro⟩, step139650⟩, True.intro⟩, step139651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37659 : Forces 13 101 9 [1,0,0,8,0,3,0,7,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step79231
  decide +kernel

theorem step37660 : Forces 13 101 9 [1,0,0,0,8,3,0,7,0,5,4,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step37661 : Forces 13 101 9 [1,0,0,0,0,3,8,7,0,5,4,2] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step37662 : Forces 13 101 9 [1,0,0,0,0,3,0,7,8,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x4c939889e5962882),(1,p 0x4c839879a4922082),(1,p 0x44739869638e1882)] ?_
  decide +kernel

theorem step16904 : Forces 13 101 8 [1,0,0,0,0,3,0,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step37656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37657⟩, step37658⟩, step37659⟩, step37660⟩, True.intro⟩, step37661⟩, True.intro⟩, step37662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16905 : Forces 13 101 8 [1,0,0,0,0,3,0,0,7,5,4,2] [] Required := by
  refine priced 10000 [(357,p 0x1954939889e6922082),(119,p 0x134c839879a4922082),(238,p 0x1344739879a48e1882),(1429,p 0x1344739869638e1882),(238,p 0x133c739869638a1082)] ?_
  decide +kernel

theorem step7807 : Forces 13 101 7 [1,0,0,0,0,3,0,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step16898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16899⟩, step16900⟩, step16901⟩, step16902⟩, True.intro⟩, step16903⟩, step16904⟩, step16905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3051 : Forces 13 101 6 [1,0,0,0,0,3,0,0,0,5,4,2] [] Required := by
  refine advance 10 12 ?_ step7807
  decide +kernel

theorem step949 : Forces 13 101 5 [1,0,0,0,0,0,3,0,0,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x65965925072689e5962882),(1,p 0x65965325072279a4922082),(1,p 0x6594d321071e69638e1882)] ?_
  decide +kernel

theorem step7808 : Forces 13 101 7 [1,4,0,0,0,0,3,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2c92839344f2c518828c2),(1,p 0x32cb299283913cd24418820c2),(1,p 0x32ca6990838f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
