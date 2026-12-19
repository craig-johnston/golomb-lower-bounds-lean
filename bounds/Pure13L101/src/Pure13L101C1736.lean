import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19456 : Forces 13 101 8 [2,1,0,0,0,4,0,0,0,0,6,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step19457 : Forces 13 101 8 [2,1,7,0,0,4,0,0,0,0,6,5] [] Required := by
  refine priced 10000 [(476,p 0x65965324e62268c41862083102),(794,p 0x6554d120e61a48841842082102),(159,p 0x5d34d120e61a2108),(793,p 0x5d344f1ce61a2108),(159,p 0x55344f1ce61a2108),(476,p 0x55344739c294a)] ?_
  decide +kernel

theorem step43590 : Forces 13 101 9 [2,1,0,7,0,4,0,0,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step43591 : Forces 13 101 9 [2,1,8,7,0,4,0,0,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step43592 : Forces 13 101 9 [2,1,0,7,8,4,0,0,0,0,6,5] [] Required := by
  refine priced 9999 [(833,p 0x32cb2992730839441c834618830c2),(834,p 0xca689e39cc),(833,p 0x4a52)] ?_
  decide +kernel

theorem step43593 : Forces 13 101 9 [2,1,0,7,0,4,8,0,0,0,6,5] [] Required := by
  refine priced 10002 [(278,p 0x32cb25a0e290622414834618830c2),(555,p 0x32caa4a0e21061e394824418820c2),(417,p 0x32ba64a0e21061e314824418820c2),(139,p 0x32aa6420e21061e314824418820c2),(139,p 0xa5284210)] ?_
  decide +kernel

theorem step43594 : Forces 13 101 9 [2,1,0,7,0,4,0,8,0,0,6,5] [] Required := by
  refine priced 10003 [(417,p 0x32c98941728e622414834618830c2),(416,p 0x32b94941320e61e314824418820c2),(417,p 0x32b94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step43595 : Forces 13 101 9 [2,1,0,7,0,4,0,0,8,0,6,5] [] Required := by
  refine priced 9999 [(69,p 0x32629265728e626414834618830c2),(417,p 0x32629265524e622394834618828c2),(139,p 0x3262925d324e61e394824418820c2),(139,p 0x32629255320e61e314824418820c2),(486,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step43596 : Forces 13 101 9 [2,1,0,7,0,4,0,0,0,8,6,5] [] Required := by
  refine priced 9997 [(333,p 0x1965728e622414834618830c2),(334,p 0x1955320e61e394824418820c2),(666,p 0x1755120e61e314824418820c2)] ?_
  decide +kernel

theorem step19458 : Forces 13 101 8 [2,1,0,7,0,4,0,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step43590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43591⟩, True.intro⟩, step43592⟩, True.intro⟩, step43593⟩, step43594⟩, step43595⟩, step43596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19459 : Forces 13 101 8 [2,1,0,0,7,4,0,0,0,0,6,5] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step19460 : Forces 13 101 8 [2,1,0,0,0,4,7,0,0,0,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step43597 : Forces 13 101 9 [2,1,0,0,0,4,0,7,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step43598 : Forces 13 101 9 [2,1,8,0,0,4,0,7,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step90612 : Forces 13 101 10 [2,1,0,8,0,4,0,7,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step90613 : Forces 13 101 10 [2,1,9,8,0,4,0,7,0,0,6,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step90614 : Forces 13 101 10 [2,1,0,8,9,4,0,7,0,0,6,5] [] Required := by
  refine priced 9998 [(235,p 0x1964c4a0a94730939441c83c718830c2),(118,p 0x1964c4a0992730839441c834618830c2),(471,p 0x1964c4a0992730839439c82c518828c2),(117,p 0x1964b4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step90615 : Forces 13 101 10 [2,1,0,8,0,4,9,7,0,0,6,5] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a05a4e292622414834618830c2),(694,p 0xcae525025271e314824418820c2),(139,p 0x65525281e314824418820c2)] ?_
  decide +kernel

theorem step90616 : Forces 13 101 10 [2,1,0,8,0,4,0,7,9,0,6,5] [] Required := by
  refine priced 10003 [(556,p 0x19314918a41524e622394834618830c2),(555,p 0x19314916a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step153825 : Forces 13 101 11 [2,1,0,8,0,4,0,7,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step153826 : Forces 13 101 11 [2,1,10,8,0,4,0,7,0,9,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153827 : Forces 13 101 11 [2,1,0,8,10,4,0,7,0,9,6,5] [] Required := by
  refine priced 10 [(1,p 0x64c4a0992730839441c834518828c2)] ?_
  decide +kernel

theorem step331074 : Forces 13 101 13 [2,1,0,8,0,4,10,7,0,9,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331075 : Forces 13 101 13 [2,1,12,8,0,4,10,7,0,9,6,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step331076 : Forces 13 101 13 [2,1,0,8,12,4,10,7,0,9,6,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step331077 : Forces 13 101 13 [2,1,0,8,0,4,10,7,12,9,6,5] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step235337 : Forces 13 101 12 [2,1,0,8,0,4,10,7,0,9,6,5] [] Required := by
  refine splitGap ?_ step331074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331075⟩, True.intro⟩, step331076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153828 : Forces 13 101 11 [2,1,0,8,0,4,10,7,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step235337
  decide +kernel

theorem step153829 : Forces 13 101 11 [2,1,0,8,0,4,0,7,10,9,6,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step90617 : Forces 13 101 10 [2,1,0,8,0,4,0,7,0,9,6,5] [] Required := by
  refine splitGap ?_ step153825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153826⟩, True.intro⟩, step153827⟩, True.intro⟩, step153828⟩, True.intro⟩, step153829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43599 : Forces 13 101 9 [2,1,0,8,0,4,0,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step90612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90613⟩, True.intro⟩, step90614⟩, True.intro⟩, step90615⟩, True.intro⟩, step90616⟩, step90617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90618 : Forces 13 101 10 [2,1,0,0,8,4,0,7,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step90619 : Forces 13 101 10 [2,1,9,0,8,4,0,7,0,0,6,5] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step90620 : Forces 13 101 10 [2,1,0,9,8,4,0,7,0,0,6,5] [] Required := by
  refine priced 9998 [(235,p 0x1964c4a0a94730939441c83c718830c2),(118,p 0x1964c4a0992730839441c834618830c2),(471,p 0x1964c4a0992730839439c82c518828c2),(117,p 0x1964b4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step90621 : Forces 13 101 10 [2,1,0,0,8,4,9,7,0,0,6,5] [] Required := by
  refine priced 10006 [(222,p 0x1964c4a0624e2d2614929134618830c2),(334,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step90622 : Forces 13 101 10 [2,1,0,0,8,4,0,7,9,0,6,5] [] Required := by
  refine priced 10002 [(556,p 0x19314918a41524e612728d34618830c2),(555,p 0x19314916a41324e610728d24418820c2)] ?_
  decide +kernel

theorem step153830 : Forces 13 101 11 [2,1,0,0,8,4,0,7,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step153831 : Forces 13 101 11 [2,1,10,0,8,4,0,7,0,9,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153832 : Forces 13 101 11 [2,1,0,10,8,4,0,7,0,9,6,5] [] Required := by
  refine priced 10 [(1,p 0x64c4a0992730839441c834518828c2)] ?_
  decide +kernel

theorem step153833 : Forces 13 101 11 [2,1,0,0,8,4,10,7,0,9,6,5] [] Required := by
  refine priced 33 [(1,p 0x64c4a0624e312618929344718838c2),(5,p 0x992940b1c318818c2),(2,p 0x25291618c6)] ?_
  decide +kernel

theorem step153834 : Forces 13 101 11 [2,1,0,0,8,4,0,7,10,9,6,5] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step90623 : Forces 13 101 10 [2,1,0,0,8,4,0,7,0,9,6,5] [] Required := by
  refine splitGap ?_ step153830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153831⟩, step153832⟩, True.intro⟩, True.intro⟩, step153833⟩, True.intro⟩, step153834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43600 : Forces 13 101 9 [2,1,0,0,8,4,0,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step90618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90619⟩, step90620⟩, True.intro⟩, True.intro⟩, step90621⟩, True.intro⟩, step90622⟩, step90623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43601 : Forces 13 101 9 [2,1,0,0,0,4,8,7,0,0,6,5] [] Required := by
  refine priced 10004 [(152,p 0x32c98940b49c5a4c4d134618830c2),(606,p 0x32b94940949c4a4c44d24418820c2),(454,p 0x195c94a04a4e3cd24418820c2),(606,p 0xca64a5034b1c318818c2),(303,p 0xa5282108)] ?_
  decide +kernel

theorem step43602 : Forces 13 101 9 [2,1,0,0,0,4,0,7,8,0,6,5] [] Required := by
  refine priced 10000 [(321,p 0x32629231482a51cc4cf34618830c2),(53,p 0x32629231482a49cc44d34618830c2),(268,p 0x32629231482649cc44d2c518820c2),(481,p 0x32629229482649cc3cd24418820c2),(160,p 0xa52839ce3491c318818c2)] ?_
  decide +kernel

theorem step90624 : Forces 13 101 10 [2,1,0,0,0,4,0,7,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step90625 : Forces 13 101 10 [2,1,9,0,0,4,0,7,0,8,6,5] [] Required := by
  refine priced 10001 [(1481,p 0xb94941120e61e68841842082102),(371,p 0xb9494111ce61a2108),(741,p 0x12948f1ce61a2108)] ?_
  decide +kernel

theorem step153835 : Forces 13 101 11 [2,1,0,9,0,4,0,7,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step153836 : Forces 13 101 11 [2,1,10,9,0,4,0,7,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153837 : Forces 13 101 11 [2,1,0,9,10,4,0,7,0,8,6,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step153838 : Forces 13 101 11 [2,1,0,9,0,4,10,7,0,8,6,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step153839 : Forces 13 101 11 [2,1,0,9,0,4,0,7,10,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step90626 : Forces 13 101 10 [2,1,0,9,0,4,0,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step153835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153836⟩, True.intro⟩, step153837⟩, True.intro⟩, step153838⟩, True.intro⟩, step153839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153840 : Forces 13 101 11 [2,1,0,0,9,4,0,7,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step153841 : Forces 13 101 11 [2,1,10,0,9,4,0,7,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153842 : Forces 13 101 11 [2,1,0,10,9,4,0,7,0,8,6,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step153843 : Forces 13 101 11 [2,1,0,0,9,4,10,7,0,8,6,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step153844 : Forces 13 101 11 [2,1,0,0,9,4,0,7,10,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step90627 : Forces 13 101 10 [2,1,0,0,9,4,0,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step153840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153841⟩, step153842⟩, True.intro⟩, True.intro⟩, step153843⟩, True.intro⟩, step153844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153845 : Forces 13 101 11 [2,1,0,0,0,4,9,7,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step153846 : Forces 13 101 11 [2,1,10,0,0,4,9,7,0,8,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step331078 : Forces 13 101 13 [2,1,0,10,0,4,9,7,0,8,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331079 : Forces 13 101 13 [2,1,12,10,0,4,9,7,0,8,6,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step331080 : Forces 13 101 13 [2,1,0,10,12,4,9,7,0,8,6,5] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step331081 : Forces 13 101 13 [2,1,0,10,0,4,9,7,12,8,6,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step235338 : Forces 13 101 12 [2,1,0,10,0,4,9,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step331078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331079⟩, True.intro⟩, step331080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153847 : Forces 13 101 11 [2,1,0,10,0,4,9,7,0,8,6,5] [] Required := by
  refine advance 10 12 ?_ step235338
  decide +kernel

theorem step153848 : Forces 13 101 11 [2,1,0,0,10,4,9,7,0,8,6,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step153849 : Forces 13 101 11 [2,1,0,0,0,4,9,7,10,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step90628 : Forces 13 101 10 [2,1,0,0,0,4,9,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step153845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153846⟩, step153847⟩, step153848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90629 : Forces 13 101 10 [2,1,0,0,0,4,0,7,9,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step43603 : Forces 13 101 9 [2,1,0,0,0,4,0,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step90624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90625⟩, step90626⟩, step90627⟩, True.intro⟩, step90628⟩, True.intro⟩, step90629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19461 : Forces 13 101 8 [2,1,0,0,0,4,0,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step43597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43598⟩, step43599⟩, step43600⟩, True.intro⟩, step43601⟩, True.intro⟩, step43602⟩, step43603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43604 : Forces 13 101 9 [2,1,0,0,0,4,0,0,7,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step43605 : Forces 13 101 9 [2,1,8,0,0,4,0,0,7,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step43606 : Forces 13 101 9 [2,1,0,8,0,4,0,0,7,0,6,5] [] Required := by
  refine priced 9999 [(69,p 0x32629265728e626414834618830c2),(417,p 0x32629265524e622394834618828c2),(139,p 0x3262925d324e61e394824418820c2),(139,p 0x32629255320e61e314824418820c2),(486,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step90630 : Forces 13 101 10 [2,1,0,0,8,4,0,0,7,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step90631 : Forces 13 101 10 [2,1,9,0,8,4,0,0,7,0,6,5] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step90632 : Forces 13 101 10 [2,1,0,9,8,4,0,0,7,0,6,5] [] Required := by
  refine priced 9999 [(278,p 0x19314932b94730939441c834618830c2),(416,p 0x19314932992730839439c834618830c2),(556,p 0xc96a49344739839ca1c318818c2),(139,p 0xa52839ce)] ?_
  decide +kernel

theorem step153850 : Forces 13 101 11 [2,1,0,0,8,4,9,0,7,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step153851 : Forces 13 101 11 [2,1,10,0,8,4,9,0,7,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153852 : Forces 13 101 11 [2,1,0,10,8,4,9,0,7,0,6,5] [] Required := by
  refine priced 9993 [(206,p 0xc98a499310718830b4144a083c718838c2),(59,p 0xc98a497250712830941442083c718838c2),(1003,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step153853 : Forces 13 101 11 [2,1,0,0,8,4,9,10,7,0,6,5] [] Required := by
  refine priced 10000 [(294,p 0x326292314814a38f34518828c2),(294,p 0x19314916a40f2c518828c2),(294,p 0x19314916a40d2c518828c2),(589,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step153854 : Forces 13 101 11 [2,1,0,0,8,4,9,0,7,10,6,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step90633 : Forces 13 101 10 [2,1,0,0,8,4,9,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step153850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153851⟩, step153852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153853⟩, True.intro⟩, step153854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90634 : Forces 13 101 10 [2,1,0,0,8,4,0,9,7,0,6,5] [] Required := by
  refine priced 51 [(3,p 0x19314918a41524e612728f34618830c2),(2,p 0x19314918a41324e610728d24418820c2),(1,p 0x1729491e39cc1c318818c2)] ?_
  decide +kernel

theorem step90635 : Forces 13 101 10 [2,1,0,0,8,4,0,0,7,9,6,5] [] Required := by
  refine priced 10000 [(476,p 0x65524e610728f34618830c2),(953,p 0x4d11ce60e728d1c318818c2),(476,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step43607 : Forces 13 101 9 [2,1,0,0,8,4,0,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step90630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90631⟩, step90632⟩, True.intro⟩, True.intro⟩, step90633⟩, step90634⟩, True.intro⟩, step90635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90636 : Forces 13 101 10 [2,1,0,0,0,4,8,0,7,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step90637 : Forces 13 101 10 [2,1,9,0,0,4,8,0,7,0,6,5] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step90638 : Forces 13 101 10 [2,1,0,9,0,4,8,0,7,0,6,5] [] Required := by
  refine priced 10002 [(196,p 0x19314932620e2d062649483c718838c2),(196,p 0x1931492a4a0e250622394824418820c2),(981,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step153855 : Forces 13 101 11 [2,1,0,0,9,4,8,0,7,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step153856 : Forces 13 101 11 [2,1,10,0,9,4,8,0,7,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153857 : Forces 13 101 11 [2,1,0,10,9,4,8,0,7,0,6,5] [] Required := by
  refine priced 9993 [(206,p 0xc98a499310718830b4144a083c718838c2),(59,p 0xc98a497250712830941442083c718838c2),(1003,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step153858 : Forces 13 101 11 [2,1,0,0,9,4,8,10,7,0,6,5] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step153859 : Forces 13 101 11 [2,1,0,0,9,4,8,0,7,10,6,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step90639 : Forces 13 101 10 [2,1,0,0,9,4,8,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step153855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153856⟩, step153857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153858⟩, True.intro⟩, step153859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90640 : Forces 13 101 10 [2,1,0,0,0,4,8,9,7,0,6,5] [] Required := by
  refine priced 10000 [(155,p 0x19314918a40c51c628c5d334618830c2),(310,p 0x64c524529044f24418820c2),(543,p 0x3262923cd24418820c2),(310,p 0x325a923cd24418820c2),(387,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step90641 : Forces 13 101 10 [2,1,0,0,0,4,8,0,7,9,6,5] [] Required := by
  refine priced 10000 [(222,p 0x54941c4a0c3cd24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(223,p 0x4c941c420c3cd1c318818c2),(444,p 0x26420e34b1c318818c2),(444,p 0x21081a2108)] ?_
  decide +kernel

theorem step43608 : Forces 13 101 9 [2,1,0,0,0,4,8,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step90636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90637⟩, step90638⟩, step90639⟩, True.intro⟩, True.intro⟩, step90640⟩, True.intro⟩, step90641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43609 : Forces 13 101 9 [2,1,0,0,0,4,0,8,7,0,6,5] [] Required := by
  refine priced 10000 [(321,p 0x32629231482a51cc4cf34618830c2),(53,p 0x32629231482a49cc44d34618830c2),(268,p 0x32629231482649cc44d2c518820c2),(481,p 0x32629229482649cc3cd24418820c2),(160,p 0xa52839ce3491c318818c2)] ?_
  decide +kernel

theorem step43610 : Forces 13 101 9 [2,1,0,0,0,4,0,0,7,8,6,5] [] Required := by
  refine priced 5 [(1,p 0xaa241cc3cd24418818c2)] ?_
  decide +kernel

theorem step19462 : Forces 13 101 8 [2,1,0,0,0,4,0,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step43604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43605⟩, step43606⟩, step43607⟩, True.intro⟩, step43608⟩, step43609⟩, True.intro⟩, step43610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43611 : Forces 13 101 9 [2,1,0,0,0,4,0,0,0,7,6,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step43612 : Forces 13 101 9 [2,1,8,0,0,4,0,0,0,7,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step90642 : Forces 13 101 10 [2,1,0,8,0,4,0,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step90643 : Forces 13 101 10 [2,1,9,8,0,4,0,0,0,7,6,5] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step90644 : Forces 13 101 10 [2,1,0,8,9,4,0,0,0,7,6,5] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step90645 : Forces 13 101 10 [2,1,0,8,0,4,9,0,0,7,6,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step153860 : Forces 13 101 11 [2,1,0,8,0,4,0,9,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step153861 : Forces 13 101 11 [2,1,10,8,0,4,0,9,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153862 : Forces 13 101 11 [2,1,0,8,10,4,0,9,0,7,6,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step331082 : Forces 13 101 13 [2,1,0,8,0,4,10,9,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331083 : Forces 13 101 13 [2,1,12,8,0,4,10,9,0,7,6,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443102 : Forces 13 101 16 [2,1,0,8,12,4,10,9,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443103 : Forces 13 101 16 [2,1,15,8,12,4,10,9,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step443104 : Forces 13 101 16 [2,1,0,8,12,4,10,9,15,7,6,5] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step428809 : Forces 13 101 15 [2,1,0,8,12,4,10,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step443102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395351 : Forces 13 101 14 [2,1,0,8,12,4,10,9,0,7,6,5] [] Required := by
  refine advance 5 7 ?_ step428809
  decide +kernel

theorem step331084 : Forces 13 101 13 [2,1,0,8,12,4,10,9,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step395351
  decide +kernel

theorem step331085 : Forces 13 101 13 [2,1,0,8,0,4,10,9,12,7,6,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step235339 : Forces 13 101 12 [2,1,0,8,0,4,10,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step331082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331083⟩, True.intro⟩, step331084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153863 : Forces 13 101 11 [2,1,0,8,0,4,10,9,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step235339
  decide +kernel

theorem step153864 : Forces 13 101 11 [2,1,0,8,0,4,0,9,10,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step90646 : Forces 13 101 10 [2,1,0,8,0,4,0,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step153860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153861⟩, True.intro⟩, step153862⟩, True.intro⟩, step153863⟩, True.intro⟩, step153864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90647 : Forces 13 101 10 [2,1,0,8,0,4,0,0,9,7,6,5] [] Required := by
  refine priced 10000 [(1333,p 0x55120e61e314824418820c2),(667,p 0x55120e61e31481c318818c2)] ?_
  decide +kernel

theorem step43613 : Forces 13 101 9 [2,1,0,8,0,4,0,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step90642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90643⟩, True.intro⟩, step90644⟩, True.intro⟩, step90645⟩, step90646⟩, step90647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90648 : Forces 13 101 10 [2,1,0,0,8,4,0,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step90649 : Forces 13 101 10 [2,1,9,0,8,4,0,0,0,7,6,5] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step90650 : Forces 13 101 10 [2,1,0,9,8,4,0,0,0,7,6,5] [] Required := by
  refine priced 10002 [(667,p 0xcb2a92730839441c834618830c2),(666,p 0x5d344739839ca1c318818c2)] ?_
  decide +kernel

theorem step90651 : Forces 13 101 10 [2,1,0,0,8,4,9,0,0,7,6,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step153865 : Forces 13 101 11 [2,1,0,0,8,4,0,9,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step153866 : Forces 13 101 11 [2,1,10,0,8,4,0,9,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153867 : Forces 13 101 11 [2,1,0,10,8,4,0,9,0,7,6,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step153868 : Forces 13 101 11 [2,1,0,0,8,4,10,9,0,7,6,5] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step153869 : Forces 13 101 11 [2,1,0,0,8,4,0,9,10,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step90652 : Forces 13 101 10 [2,1,0,0,8,4,0,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step153865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153866⟩, step153867⟩, True.intro⟩, True.intro⟩, step153868⟩, True.intro⟩, step153869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90653 : Forces 13 101 10 [2,1,0,0,8,4,0,0,9,7,6,5] [] Required := by
  refine priced 10000 [(476,p 0x65524e610728f34618830c2),(953,p 0x4d11ce60e728d1c318818c2),(476,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step43614 : Forces 13 101 9 [2,1,0,0,8,4,0,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step90648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90649⟩, step90650⟩, True.intro⟩, True.intro⟩, step90651⟩, step90652⟩, step90653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90654 : Forces 13 101 10 [2,1,0,0,0,4,8,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step90655 : Forces 13 101 10 [2,1,9,0,0,4,8,0,0,7,6,5] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step90656 : Forces 13 101 10 [2,1,0,9,0,4,8,0,0,7,6,5] [] Required := by
  refine priced 10002 [(833,p 0xcaa4a0e210622394824418820c2),(417,p 0xca64a0e21061e314824418820c2),(417,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step90657 : Forces 13 101 10 [2,1,0,0,9,4,8,0,0,7,6,5] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step153870 : Forces 13 101 11 [2,1,0,0,0,4,8,9,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step153871 : Forces 13 101 11 [2,1,10,0,0,4,8,9,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step428810 : Forces 13 101 15 [2,1,0,10,0,4,8,9,0,7,6,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step428811 : Forces 13 101 15 [2,1,14,10,0,4,8,9,0,7,6,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step428812 : Forces 13 101 15 [2,1,0,10,14,4,8,9,0,7,6,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step428813 : Forces 13 101 15 [2,1,0,10,0,4,8,9,14,7,6,5] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step395352 : Forces 13 101 14 [2,1,0,10,0,4,8,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step428810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428811⟩, True.intro⟩, step428812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331086 : Forces 13 101 13 [2,1,0,10,0,4,8,9,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step395352
  decide +kernel

theorem step235340 : Forces 13 101 12 [2,1,0,10,0,4,8,9,0,7,6,5] [] Required := by
  refine advance 5 7 ?_ step331086
  decide +kernel

theorem step153872 : Forces 13 101 11 [2,1,0,10,0,4,8,9,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step235340
  decide +kernel

theorem step153873 : Forces 13 101 11 [2,1,0,0,10,4,8,9,0,7,6,5] [] Required := by
  refine priced 2 [(2,p 0x25291218c6)] ?_
  decide +kernel

theorem step153874 : Forces 13 101 11 [2,1,0,0,0,4,8,9,10,7,6,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step90658 : Forces 13 101 10 [2,1,0,0,0,4,8,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step153870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153871⟩, step153872⟩, step153873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90659 : Forces 13 101 10 [2,1,0,0,0,4,8,0,9,7,6,5] [] Required := by
  refine priced 10000 [(222,p 0x54941c4a0c3cd24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(223,p 0x4c941c420c3cd1c318818c2),(444,p 0x26420e34b1c318818c2),(444,p 0x21081a2108)] ?_
  decide +kernel

theorem step43615 : Forces 13 101 9 [2,1,0,0,0,4,8,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step90654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90655⟩, step90656⟩, step90657⟩, True.intro⟩, True.intro⟩, step90658⟩, step90659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90660 : Forces 13 101 10 [2,1,0,0,0,4,0,8,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step90661 : Forces 13 101 10 [2,1,9,0,0,4,0,8,0,7,6,5] [] Required := by
  refine priced 10001 [(1481,p 0xb94941120e61e68841842082102),(371,p 0xb9494111ce61a2108),(741,p 0x12948f1ce61a2108)] ?_
  decide +kernel

theorem step153875 : Forces 13 101 11 [2,1,0,9,0,4,0,8,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step153876 : Forces 13 101 11 [2,1,10,9,0,4,0,8,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step153877 : Forces 13 101 11 [2,1,0,9,10,4,0,8,0,7,6,5] [] Required := by
  refine priced 9998 [(167,p 0x64c4a0c96730939441c834618830c2),(666,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step153878 : Forces 13 101 11 [2,1,0,9,0,4,10,8,0,7,6,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step153879 : Forces 13 101 11 [2,1,0,9,0,4,0,8,10,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step90662 : Forces 13 101 10 [2,1,0,9,0,4,0,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step153875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153876⟩, True.intro⟩, step153877⟩, True.intro⟩, step153878⟩, True.intro⟩, step153879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90663 : Forces 13 101 10 [2,1,0,0,9,4,0,8,0,7,6,5] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step90664 : Forces 13 101 10 [2,1,0,0,0,4,9,8,0,7,6,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step90665 : Forces 13 101 10 [2,1,0,0,0,4,0,8,9,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step43616 : Forces 13 101 9 [2,1,0,0,0,4,0,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step90660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90661⟩, step90662⟩, step90663⟩, True.intro⟩, step90664⟩, True.intro⟩, step90665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43617 : Forces 13 101 9 [2,1,0,0,0,4,0,0,8,7,6,5] [] Required := by
  refine priced 5 [(1,p 0xaa241cc3cd24418818c2)] ?_
  decide +kernel

theorem step19463 : Forces 13 101 8 [2,1,0,0,0,4,0,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step43611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43612⟩, step43613⟩, step43614⟩, True.intro⟩, step43615⟩, step43616⟩, step43617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8857 : Forces 13 101 7 [2,1,0,0,0,4,0,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step19456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19457⟩, step19458⟩, step19459⟩, True.intro⟩, step19460⟩, step19461⟩, step19462⟩, step19463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3346 : Forces 13 101 6 [2,1,0,0,0,0,4,0,0,0,0,0] [5] Required := by
  refine priced 18 [(1,p 0xcb2cb2c92839344f2c518828c2),(1,p 0xcb2cb299283913cd24418820c2),(1,p 0xcb2ca6990838f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step3347 : Forces 13 101 6 [2,1,5,0,0,0,4,0,0,0,0,0] [] Required := by
  refine priced 10 [(1,p 0x6596594c941c89e58a41842082102),(1,p 0x196595532507227962906)] ?_
  decide +kernel

theorem step3348 : Forces 13 101 6 [2,1,0,5,0,0,4,0,0,0,0,0] [] Required := by
  refine priced 10004 [(455,p 0x65965964a41c9a241482c518828c2),(227,p 0x65965954941c89e39482c518820c2),(227,p 0x65965954941c89e394824418820c2),(455,p 0x6596574c841c89a314824418820c2),(1363,p 0x325ad6),(1364,p 0x6318)] ?_
  decide +kernel

theorem step3349 : Forces 13 101 6 [2,1,0,0,5,0,4,0,0,0,0,0] [] Required := by
  refine priced 10000 [(294,p 0x65965964a41c992628f34518828c2),(294,p 0x6596595c941c890628f2c518828c2),(294,p 0x6596595c941c890628d2c518828c2),(589,p 0x6596554c841c78e628b1c318818c2),(1176,p 0x325ad6),(2647,p 0x6318)] ?_
  decide +kernel

theorem step3350 : Forces 13 101 6 [2,1,0,0,0,5,4,0,0,0,0,0] [] Required := by
  refine priced 10008 [(136,p 0x65965964c41c620c55344818840c2),(108,p 0x65965954941c4a0c44f24418820c2),(948,p 0x6596594c941c420c3cd24418820c2),(217,p 0x6596554c841c420c3cb1c318818c2),(27,p 0x32cb29a6420e34b1c318818c2),(109,p 0x32cb29a2420e34b1c318818c2),(54,p 0x6595d344841c314a1c318818c2)] ?_
  decide +kernel

theorem step3351 : Forces 13 101 6 [2,1,0,0,0,0,4,5,0,0,0,0] [] Required := by
  refine priced 10004 [(556,p 0x65965931281693934512c518828c2),(555,p 0x65965525281293913cb24418820c2),(556,p 0x32cb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step3352 : Forces 13 101 6 [2,1,0,0,0,0,4,0,5,0,0,0] [] Required := by
  refine priced 10001 [(435,p 0x65964c524c9483934cf34618828c2),(217,p 0x65964c524a9283933cd2c518820c2),(218,p 0x65964c524a9283933cd24418820c2),(434,p 0x65964c524992838f3cb24418818c2),(1305,p 0x325ad6),(2174,p 0x6318)] ?_
  decide +kernel

theorem step3353 : Forces 13 101 6 [2,1,0,0,0,0,4,0,0,5,0,0] [] Required := by
  refine priced 10004 [(556,p 0x659316a32c96839344f2c518828c2),(555,p 0x659316a2e99083913cd24418820c2),(556,p 0x659316a2a890838f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
