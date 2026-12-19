import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1899 : Forces 14 118 7 [1,0,0,0,0,4,0,3,0,0,0,5,2] [6] Required := by
  refine priced 58 [(4,p 0x36db65a5054939889e6962882),(2,p 0x36daa52504c839879a4922082),(2,p 0x36aa64a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1900 : Forces 14 118 7 [1,6,0,0,0,4,0,3,0,0,0,5,2] [] Required := by
  refine collision 0 2 11 13 7 ?_
  decide +kernel

theorem step9845 : Forces 14 118 9 [1,0,6,0,0,4,0,3,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step35825 : Forces 14 118 11 [1,8,6,0,0,4,0,3,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step35826 : Forces 14 118 11 [1,8,6,10,0,4,0,3,0,0,0,5,2] [] Required := by
  refine priced 10000 [(122,p 0x6db54a4a0992731118a40c51852882942),(244,p 0x1b6d529282641cc3c62902946),(488,p 0x1b6d529282641cc3462902946),(487,p 0x1b5d529282641cc3462902946),(244,p 0xdaea94941320e61a3148),(488,p 0xdaea9494111ce61a2948)] ?_
  decide +kernel

theorem step35827 : Forces 14 118 11 [1,8,6,0,10,4,0,3,0,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step35828 : Forces 14 118 11 [1,8,6,0,0,4,10,3,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step35829 : Forces 14 118 11 [1,8,6,0,0,4,0,3,10,0,0,5,2] [] Required := by
  refine priced 10004 [(513,p 0x6db35491aa41528e62678c41862083102),(43,p 0x6db35491aa41524e62268c41862083102),(256,p 0x6d7294914a41320e61a58841842082102),(470,p 0xdaa52924483986922106),(299,p 0xd94a50739c6922106)] ?_
  decide +kernel

theorem step68026 : Forces 14 118 12 [1,8,6,0,0,4,0,3,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step68027 : Forces 14 118 12 [1,8,6,11,0,4,0,3,0,10,0,5,2] [] Required := by
  refine priced 9999 [(244,p 0x366ad454a4a0a92731118a40c51852882942),(1341,p 0xd9ab51529282641cc3462902946),(122,p 0x6cb5a8a94941320e61a2948),(488,p 0x992940739c294a)] ?_
  decide +kernel

theorem step68028 : Forces 14 118 12 [1,8,6,0,11,4,0,3,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step68029 : Forces 14 118 12 [1,8,6,0,0,4,11,3,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step68030 : Forces 14 118 12 [1,8,6,0,0,4,0,3,11,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step68031 : Forces 14 118 12 [1,8,6,0,0,4,0,3,0,10,11,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xa94941120e61a58841842082102),(833,p 0x2a52504483986922106),(3333,p 0x294a)] ?_
  decide +kernel

theorem step35830 : Forces 14 118 11 [1,8,6,0,0,4,0,3,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step68026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68027⟩, step68028⟩, True.intro⟩, step68029⟩, True.intro⟩, step68030⟩, True.intro⟩, step68031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35831 : Forces 14 118 11 [1,8,6,0,0,4,0,3,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step18965 : Forces 14 118 10 [1,8,6,0,0,4,0,3,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step35825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35826⟩, step35827⟩, True.intro⟩, step35828⟩, True.intro⟩, step35829⟩, step35830⟩, step35831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9846 : Forces 14 118 9 [1,8,6,0,0,4,0,3,0,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step18965
  decide +kernel

theorem step9847 : Forces 14 118 9 [1,0,6,8,0,4,0,3,0,0,0,5,2] [] Required := by
  refine priced 9997 [(135,p 0xdb6d9a941528e62641481ca31a3082),(135,p 0xdb6d9a941324e622314818a31a3082),(135,p 0xdb6a94941324e61e314818a3122082),(271,p 0xdb6a94941324e61e314814a3122082),(135,p 0xdb6a94941320e61e314814a3122082),(135,p 0x6db54a4a0990730f18a4122082),(135,p 0x6db54a4a0990730d18a4122082),(270,p 0x6d754a4a0990730d18a4122082),(135,p 0x6d754a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step9848 : Forces 14 118 9 [1,0,6,0,8,4,0,3,0,0,0,5,2] [] Required := by
  refine priced 9998 [(526,p 0xdb6d9a941528e612729118831a3082),(237,p 0xdb6a94941120e610728d1883122082),(158,p 0xdb6a94941120e610728b10830e1882),(263,p 0x1b55325282239cc10840e1882),(527,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step9849 : Forces 14 118 9 [1,0,6,0,0,4,8,3,0,0,0,5,2] [] Required := by
  refine priced 10007 [(132,p 0xdb6d9a940d49c6a4c5552483264882),(131,p 0xdb6d96940a49c4a4c44f1883162882),(790,p 0x6db54a4a04a4e3cd1083122082),(526,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step9850 : Forces 14 118 9 [1,0,6,0,0,4,0,3,8,0,0,5,2] [] Required := by
  refine priced 10003 [(510,p 0xdb66a9235482a51cc4d118831a3082),(63,p 0xdb65a9229482649cc34d1883122082),(191,p 0xdb65a9229482649cc34b1083122082),(382,p 0x6d529492241cc34910830e1882),(319,p 0x6ca52839ce34910830e1882)] ?_
  decide +kernel

theorem step9851 : Forces 14 118 9 [1,0,6,0,0,4,0,3,0,8,0,5,2] [] Required := by
  refine priced 125 [(3,p 0xd9ab51b35282a51cc4cf18831a3082),(2,p 0xd9ab51b35282a49cc44d1883162882),(7,p 0xd9ab51529282641cc44d1483122082),(3,p 0xd9ab51529282641cc3cb1083122082),(1,p 0xd98b51529282241cc34910830e1882)] ?_
  decide +kernel

theorem step9852 : Forces 14 118 9 [1,0,6,0,0,4,0,3,0,0,8,5,2] [] Required := by
  refine priced 10002 [(38,p 0x6db35282e51cc4d11c831a3082),(363,p 0x6db35282649cc44d18831a3082),(38,p 0x6d92d282649cc44d18831a3082),(305,p 0x6d92d282649cc44d1883122082),(38,p 0x6d529282641cc44d1883122082),(20,p 0x5d325282241cc34d1883122082),(858,p 0x5d325282241cc34910830e1882)] ?_
  decide +kernel

theorem step4173 : Forces 14 118 8 [1,0,6,0,0,4,0,3,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9846⟩, True.intro⟩, step9847⟩, step9848⟩, True.intro⟩, step9849⟩, True.intro⟩, step9850⟩, step9851⟩, step9852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1901 : Forces 14 118 7 [1,0,6,0,0,4,0,3,0,0,0,5,2] [] Required := by
  refine advance 11 13 ?_ step4173
  decide +kernel

theorem step1902 : Forces 14 118 7 [1,0,0,6,0,4,0,3,0,0,0,5,2] [] Required := by
  refine priced 10004 [(156,p 0x1b6db35282a51cc4c929069a3082),(157,p 0x1b6db35282649cc44829069a3082),(312,p 0x1b6d729282649cc3c62905922082),(313,p 0x1b6d529282649cc3c62905922082),(312,p 0x1b6d529282641cc3c62904922082),(313,p 0x2d6b0a1082),(312,p 0xa1082)] ?_
  decide +kernel

theorem step1903 : Forces 14 118 7 [1,0,0,0,6,4,0,3,0,0,0,5,2] [] Required := by
  refine priced 9998 [(263,p 0x1b6db35282a51cc24e52269a3082),(62,p 0x1b6db31282649cc24e52269a3082),(263,p 0x1b6db31282649cc24e51e69a3082),(75,p 0x1b6d529282641cc20e51e6962882),(313,p 0x1b6d529282241cc20e51648e1882),(263,p 0xdaa99294111ce61238e1882),(150,p 0x5ca52838a1082),(457,p 0xa1082)] ?_
  decide +kernel

theorem step1904 : Forces 14 118 7 [1,0,0,0,0,4,6,3,0,0,0,5,2] [] Required := by
  refine priced 10000 [(247,p 0x1b6db35281893894989a26962882),(617,p 0xdb6a94940a49c89a5922082),(247,p 0xdb6a94940949c8965922082),(124,p 0xdae992940949c69648e1882),(246,p 0xdaa992940949c59648e1882),(124,p 0x16b58b10840a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step1905 : Forces 14 118 7 [1,0,0,0,0,4,0,3,6,0,0,5,2] [] Required := by
  refine priced 9998 [(479,p 0x1b6cd5246a9054a39899e69a3082),(377,p 0x1b6cb52452904c939879a5922082),(137,p 0xdae52924c839869a4922082),(240,p 0x36529444739869238e1882),(68,p 0x1ab5911ce61238a1082),(514,p 0xa1082)] ?_
  decide +kernel

theorem step1906 : Forces 14 118 7 [1,0,0,0,0,4,0,3,0,6,0,5,2] [] Required := by
  refine priced 10000 [(357,p 0x1b356a366a505ca398aa279a3082),(357,p 0x1b356a2a52504c839879a4922082),(298,p 0x1b356a2a525044839869a4922082),(238,p 0x1b356a2a525044839869648e1882),(238,p 0x529438a1082),(238,p 0x38a1082),(298,p 0xa1082)] ?_
  decide +kernel

theorem step9853 : Forces 14 118 9 [1,0,0,0,0,4,0,3,0,0,6,5,2] [8] Required := by
  refine priced 58 [(4,p 0xdb65a5054939889e6962882),(2,p 0xdaa52504c839879a4922082),(2,p 0xaa64a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step35832 : Forces 14 118 11 [1,8,0,0,0,4,0,3,0,0,6,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step35833 : Forces 14 118 11 [1,8,10,0,0,4,0,3,0,0,6,5,2] [] Required := by
  refine priced 10001 [(417,p 0x36b94941120e61a68841842082102),(416,p 0x36a92941120e61a68841842082102),(1667,p 0xba64a504473986922106),(1667,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step35834 : Forces 14 118 11 [1,8,0,10,0,4,0,3,0,0,6,5,2] [] Required := by
  refine priced 10000 [(351,p 0x36d9a941524e626414834618830c2),(288,p 0x36c96941324e62231482c418820c2),(288,p 0x36a94941320e61a314824418820c2),(31,p 0x36a92941120e61a314824318818c2),(480,p 0x2e992941120e61a294824318818c2)] ?_
  decide +kernel

theorem step35835 : Forces 14 118 11 [1,8,0,0,10,4,0,3,0,0,6,5,2] [] Required := by
  refine priced 10004 [(90,p 0x36d9a941528e612729134618830c2),(451,p 0x36d9a941524e612729134618830c2),(270,p 0x36a94941120e60e728d24418820c2),(180,p 0x174c94a0890730b1c318818c2),(450,p 0x174c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step35836 : Forces 14 118 11 [1,8,0,0,0,4,10,3,0,0,6,5,2] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step35837 : Forces 14 118 11 [1,8,0,0,0,4,0,3,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 13 13 ?_
  decide +kernel

theorem step35838 : Forces 14 118 11 [1,8,0,0,0,4,0,3,0,10,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc34d24318818c2)] ?_
  decide +kernel

theorem step18966 : Forces 14 118 10 [1,8,0,0,0,4,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step35832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35833⟩, step35834⟩, step35835⟩, True.intro⟩, step35836⟩, True.intro⟩, step35837⟩, step35838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9854 : Forces 14 118 9 [1,8,0,0,0,4,0,3,0,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step18966
  decide +kernel

theorem step9855 : Forces 14 118 9 [1,0,8,0,0,4,0,3,0,0,6,5,2] [] Required := by
  refine priced 10002 [(38,p 0x6db35282e51cc4d11c831a3082),(363,p 0x6db35282649cc44d18831a3082),(38,p 0x6d92d282649cc44d18831a3082),(305,p 0x6d92d282649cc44d1883122082),(38,p 0x6d529282641cc44d1883122082),(20,p 0x5d325282241cc34d1883122082),(858,p 0x5d325282241cc34910830e1882)] ?_
  decide +kernel

theorem step9856 : Forces 14 118 9 [1,0,0,8,0,4,0,3,0,0,6,5,2] [] Required := by
  refine priced 10002 [(351,p 0x6db35282a49cc4c829069a3082),(175,p 0x6d529282649cc3c62904922082),(702,p 0x6d529282641cc3c62904922082),(88,p 0x5d325282241cc34629048e1882),(175,p 0x4c94a038a1082)] ?_
  decide +kernel

theorem step9857 : Forces 14 118 9 [1,0,0,0,8,4,0,3,0,0,6,5,2] [] Required := by
  refine priced 10003 [(610,p 0x6db35282a49cc24e52269a3082),(122,p 0x6d525282241cc20e51a48e1882),(61,p 0x6d325282241cc20e51a48e1882),(122,p 0x36992941120e61648e1882),(365,p 0x2a99294111ce61238e1882),(366,p 0xa52838a1082)] ?_
  decide +kernel

theorem step9858 : Forces 14 118 9 [1,0,0,0,0,4,8,3,0,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step9859 : Forces 14 118 9 [1,0,0,0,0,4,0,3,8,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step9860 : Forces 14 118 9 [1,0,0,0,0,4,0,3,0,8,6,5,2] [] Required := by
  refine priced 9998 [(182,p 0x366a5054a398aa269a3082),(30,p 0x366a5054a3989a269a3082),(91,p 0x366a504c93989a269a3082),(30,p 0x366a504c939889a69a3082),(182,p 0x2e5a504c939879a6922082),(606,p 0x2a52504c839879a4922082),(303,p 0x264a5044739869238e1882),(364,p 0xa1082)] ?_
  decide +kernel

theorem step4174 : Forces 14 118 8 [1,0,0,0,0,4,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step9853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9854⟩, step9855⟩, step9856⟩, step9857⟩, True.intro⟩, step9858⟩, True.intro⟩, step9859⟩, step9860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1907 : Forces 14 118 7 [1,0,0,0,0,4,0,3,0,0,6,5,2] [] Required := by
  refine advance 11 13 ?_ step4174
  decide +kernel

theorem step999 : Forces 14 118 6 [1,0,0,0,0,4,0,3,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step1899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1900⟩, step1901⟩, step1902⟩, step1903⟩, True.intro⟩, step1904⟩, True.intro⟩, step1905⟩, step1906⟩, step1907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386 : Forces 14 118 5 [1,0,0,0,0,0,4,3,0,0,0,0,2] [] Required := by
  refine priced 9998 [(74,p 0xdb6db66a5035272a9a27962882),(148,p 0xdb6db662502d27269a25962882),(148,p 0xdb6dae5a502927268a25962882),(37,p 0xdb6dae52502927268a25962882),(37,p 0xdb6dae525029272689a5962882),(149,p 0xdb6dae525029272689a5922082),(518,p 0xdb6daa52502527228965922082),(296,p 0xdb6ba64a5025272259648e1882),(74,p 0x365ad614a50a1082),(556,p 0x358c0a1082)] ?_
  decide +kernel

theorem step387 : Forces 14 118 5 [1,0,0,0,0,0,0,3,4,0,0,0,2] [] Required := by
  refine priced 10004 [(266,p 0xdb6d9aa48d520baa9a269a3082),(17,p 0xdb6d9aa48d520ba699e6962882),(65,p 0xdb6d9aa48d520ba699a6962882),(266,p 0xdb6d9aa48d520aa699a6962882),(18,p 0xdb6d9aa48b520aa689a6962882),(307,p 0xdb6a94a48a5209a669a5922082),(29,p 0x1b6ca5289a669648e1882),(260,p 0x1b6ca52889a59238e1882),(106,p 0x1b356b1a59238a1082),(455,p 0x358c0a1082)] ?_
  decide +kernel

theorem step1000 : Forces 14 118 6 [1,0,0,0,0,0,0,3,0,4,0,0,2] [5] Required := by
  refine priced 58 [(4,p 0xdb66ad46cb4a0aa689e6962882),(2,p 0xdb66ad454a4a09a279a4922082),(2,p 0x366ad64c94a089e69238e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step1001 : Forces 14 118 6 [1,5,0,0,0,0,0,3,0,4,0,0,2] [] Required := by
  refine priced 10001 [(258,p 0x6db356a366a5055544f34618830c2),(74,p 0x6db356a2e5a5055144d2c518828c2),(554,p 0x6db356a2e525055144d2c418820c2),(221,p 0x6db356a2e52504d144d2c418820c2),(55,p 0x6db356a2a525045134b24418820c2),(93,p 0x6db356a2a525045134b24318818c2),(110,p 0x6b1834529418c6),(1218,p 0x6318)] ?_
  decide +kernel

theorem step1002 : Forces 14 118 6 [1,0,5,0,0,0,0,3,0,4,0,0,2] [] Required := by
  refine priced 10000 [(640,p 0x6db356a325a5055344d1883162882),(260,p 0x6db356a2e525055144d1483122082),(24,p 0x6db356a2a52504d144b1483122082),(142,p 0x6db356a2a52504d13cb1483122082),(24,p 0x6db356a2a52504513cb1483122082),(47,p 0x6db356a2a52504513cb10830e1882),(166,p 0x6db356a2a525045134b10830e1882),(119,p 0x6b183cd14a50e1882),(426,p 0x6b1818c60a1082)] ?_
  decide +kernel

theorem step1003 : Forces 14 118 6 [1,0,0,5,0,0,0,3,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x6db356a365a505534472906962882),(1,p 0x6db356a2a52504d13c62904922082),(1,p 0x358c0a1082)] ?_
  decide +kernel

theorem step1004 : Forces 14 118 6 [1,0,0,0,5,0,0,3,0,4,0,0,2] [] Required := by
  refine priced 10000 [(417,p 0x6db356a365a5055320c51e6962882),(416,p 0x6db356a2e5a5055320c51a6962882),(417,p 0x6db356a2a52504511cc51648e1882),(833,p 0x358c0a1082)] ?_
  decide +kernel

theorem step1005 : Forces 14 118 6 [1,0,0,0,0,5,0,3,0,4,0,0,2] [] Required := by
  refine priced 10003 [(203,p 0x6db356a366a5054a398aa269a3082),(135,p 0x6db356a366a5054a39889a69a3082),(135,p 0x6db356a2e5a504c839889a6922082),(135,p 0x6db356a2a52504c839889a4922082),(541,p 0x6db356a2a52504c839879a4922082),(135,p 0x6db356a2a525044839879648e1882),(270,p 0xd63038a1082),(203,p 0x358c0a1082)] ?_
  decide +kernel

theorem step1006 : Forces 14 118 6 [1,0,0,0,0,0,5,3,0,4,0,0,2] [] Required := by
  refine priced 9998 [(74,p 0x6db356a366a5035272a9a27962882),(148,p 0x6db356a3662502d27269a25962882),(148,p 0x6db356a2e5a502927268a25962882),(37,p 0x6db356a2e52502927268a25962882),(37,p 0x6db356a2e525029272689a5962882),(149,p 0x6db356a2e525029272689a5922082),(518,p 0x6db356a2a52502527228965922082),(296,p 0x6db2d6a264a5025272259648e1882),(74,p 0x365ad614a50a1082),(556,p 0x358c0a1082)] ?_
  decide +kernel

theorem step1007 : Forces 14 118 6 [1,0,0,0,0,0,0,3,5,4,0,0,2] [] Required := by
  refine priced 58 [(4,p 0x6db356a1ab48b5a0aa689e6962882),(2,p 0x1b6cd5a89a279a4922082),(2,p 0x6cd5ac89e69238e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step1008 : Forces 14 118 6 [1,0,0,0,0,0,0,3,0,4,5,0,2] [] Required := by
  refine priced 10002 [(31,p 0x6cd62c6b146cd4a0ba689e6962882),(546,p 0x6cd62c6b146cb4a0aa689e6962882),(31,p 0x6cd62c6b146cb4a0aa289a5962882),(85,p 0x6cd62c6b145ca4a09a289a4922082),(155,p 0x6cd62c6b145ca4a09a279a4922082),(232,p 0x6cd62c6b1454a4a09a279a4922082),(85,p 0x6cd62c6b1454a4a08a279a38e1882),(155,p 0x1b358b1ac50a4a489e69238e1882),(61,p 0xd9ac58d62889a69238e1882),(11,p 0x1b358b1ac50839c59238e1882),(61,p 0xd9ac58d62859238e1882),(1,p 0x1b358b1ac50b10840a1082)] ?_
  decide +kernel

theorem step1908 : Forces 14 118 7 [1,0,0,0,0,0,0,3,0,4,0,5,2] [6] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0aa689e6962882),(2,p 0x366ad454a4a09a279a4922082),(2,p 0x6ad64c94a089e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1909 : Forces 14 118 7 [1,6,0,0,0,0,0,3,0,4,0,5,2] [] Required := by
  refine collision 0 2 11 13 7 ?_
  decide +kernel

theorem step1910 : Forces 14 118 7 [1,0,6,0,0,0,0,3,0,4,0,5,2] [] Required := by
  refine priced 10002 [(111,p 0x1b356a366a5055544f18831a3082),(167,p 0x1b356a366a5055544d1883162882),(222,p 0x1b356a325a5055344d1883162882),(611,p 0x1b356a2a52504d144b1483122082),(167,p 0x1b356a2a52504d134b1483122082),(333,p 0xd14a50a1082),(222,p 0x18c60a1082)] ?_
  decide +kernel

theorem step1911 : Forces 14 118 7 [1,0,0,6,0,0,0,3,0,4,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a365a505534472906962882),(1,p 0x1b356a2a52504d13c62904922082)] ?_
  decide +kernel

theorem step1912 : Forces 14 118 7 [1,0,0,0,6,0,0,3,0,4,0,5,2] [] Required := by
  refine priced 9996 [(175,p 0x1b356a366a505d528c52289a3082),(439,p 0x1b356a365a5055120c51a6962882),(175,p 0x1b356a2e52504d120c51a5962882),(176,p 0x1b356a2a52504d120c51658e1882),(175,p 0x1b356a2a525045120c51648e1882),(965,p 0xa1082)] ?_
  decide +kernel

theorem step1913 : Forces 14 118 7 [1,0,0,0,0,6,0,3,0,4,0,5,2] [] Required := by
  refine priced 10000 [(357,p 0x1b356a366a505ca398aa279a3082),(357,p 0x1b356a2a52504c839879a4922082),(298,p 0x1b356a2a525044839869a4922082),(238,p 0x1b356a2a525044839869648e1882),(238,p 0x529438a1082),(238,p 0x38a1082),(298,p 0xa1082)] ?_
  decide +kernel

theorem step1914 : Forces 14 118 7 [1,0,0,0,0,0,6,3,0,4,0,5,2] [] Required := by
  refine priced 10003 [(38,p 0x1b356a366a5035272eaa289a3082),(377,p 0x1b356a365a5029272689e6962882),(189,p 0x1b356a2e525029272289a5962882),(188,p 0x1b356a2a525029272289a4922082),(151,p 0x1b356a2a525025272279a4922082),(189,p 0x1b356a2a52502527227964922082),(189,p 0x1b356a2a525025272279648e1882),(75,p 0x34529438a1082),(510,p 0xa1082)] ?_
  decide +kernel

theorem step1915 : Forces 14 118 7 [1,0,0,0,0,0,0,3,6,4,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0aa689e6962882),(2,p 0x6cd5a89a279a4922082),(2,p 0xd5ac89e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1916 : Forces 14 118 7 [1,0,0,0,0,0,0,3,0,4,6,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cb4a0aa689e6962882),(2,p 0x54a4a09a279a4922082),(2,p 0x4c94a089e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1009 : Forces 14 118 6 [1,0,0,0,0,0,0,3,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step1908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1909⟩, step1910⟩, step1911⟩, step1912⟩, step1913⟩, step1914⟩, True.intro⟩, step1915⟩, True.intro⟩, step1916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388 : Forces 14 118 5 [1,0,0,0,0,0,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step1000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1001⟩, step1002⟩, step1003⟩, step1004⟩, step1005⟩, step1006⟩, True.intro⟩, step1007⟩, True.intro⟩, step1008⟩, step1009⟩, True.intro⟩
  decide +kernel

end Pure14L118
