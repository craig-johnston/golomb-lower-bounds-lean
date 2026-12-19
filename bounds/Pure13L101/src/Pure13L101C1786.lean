import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19816 : Forces 13 101 8 [2,1,0,0,0,5,0,6,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step19817 : Forces 13 101 8 [2,1,7,0,0,5,0,6,0,0,0,4] [] Required := by
  refine priced 9999 [(588,p 0xcb2c98941524e62268c41862083102),(588,p 0xcb2a92941120e61a48841842082102),(589,p 0xcae99294111ce61a2108),(588,p 0x32a92948739c294a)] ?_
  decide +kernel

theorem step44591 : Forces 13 101 9 [2,1,0,7,0,5,0,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step44592 : Forces 13 101 9 [2,1,8,7,0,5,0,6,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x65964c4a099273111ca40a51852882942),(1,p 0xcb2c92941320e61e3148),(1,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step44593 : Forces 13 101 9 [2,1,0,7,8,5,0,6,0,0,0,4] [] Required := by
  refine priced 9999 [(175,p 0x65964c4a0a94730939441c83c718838c2),(88,p 0x65964c4a0992730839441c834618830c2),(614,p 0x65964c4a0992730839439c82c518828c2),(88,p 0x65964a4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step44594 : Forces 13 101 9 [2,1,0,7,0,5,8,6,0,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x65964c4a0524e292622414834618830c2),(833,p 0x32cae525025271e314824418820c2),(417,p 0x2e5294)] ?_
  decide +kernel

theorem step44595 : Forces 13 101 9 [2,1,0,7,0,5,0,6,8,0,0,4] [] Required := by
  refine priced 10000 [(370,p 0x659314918a41528e622394834618830c2),(371,p 0x659314918a41324e62239482c518828c2),(370,p 0x659314914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step44596 : Forces 13 101 9 [2,1,0,7,0,5,0,6,0,8,0,4] [] Required := by
  refine priced 10002 [(463,p 0x64c5a8c98941728e622414834618830c2),(463,p 0x64c5a8b94941320e61e314824418820c2),(93,p 0x64c5a8b94941120e61e314824418820c2),(92,p 0x64c5a8b94941120e61a314824418820c2),(93,p 0x64c5a8a92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step91889 : Forces 13 101 10 [2,1,0,7,0,5,0,6,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91890 : Forces 13 101 10 [2,1,9,7,0,5,0,6,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91891 : Forces 13 101 10 [2,1,0,7,9,5,0,6,0,0,8,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step91892 : Forces 13 101 10 [2,1,0,7,0,5,9,6,0,0,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a05a4e292622414834618830c2),(694,p 0xcae525025271e314824418820c2),(139,p 0x65525281e314824418820c2)] ?_
  decide +kernel

theorem step91893 : Forces 13 101 10 [2,1,0,7,0,5,0,6,9,0,8,4] [] Required := by
  refine priced 204 [(9,p 0x19314918a41728e626414834618830c2),(1,p 0x19314918a41524e622394834618830c2),(2,p 0x19314914a41320e61a314824418820c2),(10,p 0x192d4914a41320e61a314824418820c2),(2,p 0x192d4914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step155247 : Forces 13 101 11 [2,1,0,7,0,5,0,6,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155248 : Forces 13 101 11 [2,1,10,7,0,5,0,6,0,9,8,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step155249 : Forces 13 101 11 [2,1,0,7,10,5,0,6,0,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155250 : Forces 13 101 11 [2,1,0,7,0,5,10,6,0,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step155251 : Forces 13 101 11 [2,1,0,7,0,5,0,6,10,9,8,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step91894 : Forces 13 101 10 [2,1,0,7,0,5,0,6,0,9,8,4] [] Required := by
  refine splitGap ?_ step155247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155248⟩, True.intro⟩, step155249⟩, True.intro⟩, step155250⟩, True.intro⟩, step155251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44597 : Forces 13 101 9 [2,1,0,7,0,5,0,6,0,0,8,4] [] Required := by
  refine splitGap ?_ step91889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91890⟩, True.intro⟩, step91891⟩, True.intro⟩, step91892⟩, True.intro⟩, step91893⟩, step91894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19818 : Forces 13 101 8 [2,1,0,7,0,5,0,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step44591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44592⟩, True.intro⟩, step44593⟩, True.intro⟩, step44594⟩, True.intro⟩, step44595⟩, step44596⟩, step44597⟩, True.intro⟩
  decide +kernel

theorem step44598 : Forces 13 101 9 [2,1,0,0,7,5,0,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step44599 : Forces 13 101 9 [2,1,8,0,7,5,0,6,0,0,0,4] [] Required := by
  refine priced 9998 [(175,p 0x65964c4a0a94730939478c41862083102),(439,p 0x65964c4a0a94730939468c41862083102),(175,p 0x65964a4a0992730839468c41862083102),(307,p 0xcaa992940739c2108),(44,p 0xc94a50739c2108),(1316,p 0x64a52839ce),(351,p 0x325294)] ?_
  decide +kernel

theorem step44600 : Forces 13 101 9 [2,1,0,8,7,5,0,6,0,0,0,4] [] Required := by
  refine priced 9999 [(175,p 0x65964c4a0a94730939441c83c718838c2),(88,p 0x65964c4a0992730839441c834618830c2),(614,p 0x65964c4a0992730839439c82c518828c2),(88,p 0x65964a4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step44601 : Forces 13 101 9 [2,1,0,0,7,5,8,6,0,0,0,4] [] Required := by
  refine priced 10006 [(90,p 0x65964c4a0624e312616929334618830c2),(451,p 0x65964c4a0524e292612929134618830c2),(1171,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step44602 : Forces 13 101 9 [2,1,0,0,7,5,0,6,8,0,0,4] [] Required := by
  refine priced 10000 [(89,p 0x659314918a41930e616729334618830c2),(711,p 0x659314918a41528e612728d34618830c2),(133,p 0x32c94a48a52088e73091c318818c2)] ?_
  decide +kernel

theorem step91895 : Forces 13 101 10 [2,1,0,0,7,5,0,6,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step91896 : Forces 13 101 10 [2,1,9,0,7,5,0,6,0,8,0,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step91897 : Forces 13 101 10 [2,1,0,9,7,5,0,6,0,8,0,4] [] Required := by
  refine priced 10003 [(256,p 0x3262d464c4a0992730839441c834618830c2),(513,p 0x3262d464c4a0992730839439c82c518828c2),(257,p 0x3262d464b4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step91898 : Forces 13 101 10 [2,1,0,0,7,5,9,6,0,8,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step91899 : Forces 13 101 10 [2,1,0,0,7,5,0,6,9,8,0,4] [] Required := by
  refine priced 42 [(3,p 0x3262d4316918b41728e612728f34618830c2),(1,p 0x64c5a888e730b1c318818c2),(1,p 0xc96b5091c318818c2)] ?_
  decide +kernel

theorem step155252 : Forces 13 101 11 [2,1,0,0,7,5,0,6,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155253 : Forces 13 101 11 [2,1,10,0,7,5,0,6,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155254 : Forces 13 101 11 [2,1,0,10,7,5,0,6,0,8,9,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155255 : Forces 13 101 11 [2,1,0,0,7,5,10,6,0,8,9,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step155256 : Forces 13 101 11 [2,1,0,0,7,5,0,6,10,8,9,4] [] Required := by
  refine priced 10003 [(667,p 0x1528e612728f34618830c2),(666,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step91900 : Forces 13 101 10 [2,1,0,0,7,5,0,6,0,8,9,4] [] Required := by
  refine splitGap ?_ step155252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155253⟩, step155254⟩, True.intro⟩, True.intro⟩, step155255⟩, True.intro⟩, step155256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44603 : Forces 13 101 9 [2,1,0,0,7,5,0,6,0,8,0,4] [] Required := by
  refine splitGap ?_ step91895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91896⟩, step91897⟩, True.intro⟩, True.intro⟩, step91898⟩, True.intro⟩, step91899⟩, True.intro⟩, step91900⟩, True.intro⟩
  decide +kernel

theorem step44604 : Forces 13 101 9 [2,1,0,0,7,5,0,6,0,0,8,4] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step19819 : Forces 13 101 8 [2,1,0,0,7,5,0,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step44598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44599⟩, step44600⟩, True.intro⟩, True.intro⟩, step44601⟩, True.intro⟩, step44602⟩, step44603⟩, step44604⟩, True.intro⟩
  decide +kernel

theorem step19820 : Forces 13 101 8 [2,1,0,0,0,5,7,6,0,0,0,4] [] Required := by
  refine priced 10003 [(178,p 0xcb2c98940c49c5a4c4d13c718838c2),(889,p 0xcb2b94940949c4a4c44d24418820c2),(133,p 0x6595494a04a4e3cd24418820c2),(400,p 0xcb24a523491c318818c2),(444,p 0x5ca5282108)] ?_
  decide +kernel

theorem step19821 : Forces 13 101 8 [2,1,0,0,0,5,0,6,7,0,0,4] [] Required := by
  refine priced 10001 [(417,p 0xcb2629231482e51cc4cf34618830c2),(166,p 0xcb2629231482a49cc44d34618830c2),(334,p 0xcb262922d482649cc3cd24418820c2),(83,p 0xcb25a9229482649cc3cb24418820c2),(167,p 0x64a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step44605 : Forces 13 101 9 [2,1,0,0,0,5,0,6,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44606 : Forces 13 101 9 [2,1,8,0,0,5,0,6,0,7,0,4] [] Required := by
  refine priced 10000 [(339,p 0x64c5a8c98941528e62678c41862083102),(1017,p 0x64c5a8a94941120e61a58841842082102),(508,p 0x64c5a8a9294111ce61a2108),(339,p 0x16b58739c294a),(848,p 0xb5ac294a)] ?_
  decide +kernel

theorem step44607 : Forces 13 101 9 [2,1,0,8,0,5,0,6,0,7,0,4] [] Required := by
  refine priced 10002 [(463,p 0x64c5a8c98941728e622414834618830c2),(463,p 0x64c5a8b94941320e61e314824418820c2),(93,p 0x64c5a8b94941120e61e314824418820c2),(92,p 0x64c5a8b94941120e61a314824418820c2),(93,p 0x64c5a8a92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step91901 : Forces 13 101 10 [2,1,0,0,8,5,0,6,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step91902 : Forces 13 101 10 [2,1,9,0,8,5,0,6,0,7,0,4] [] Required := by
  refine priced 10002 [(172,p 0x3262d464c4a0a94730939478c41862083102),(345,p 0x3262d464c4a0a92730839478c41862083102),(173,p 0x3262d464c4a0a92730839468c41862082902),(689,p 0x19316a2a4a504473982908),(862,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step91903 : Forces 13 101 10 [2,1,0,9,8,5,0,6,0,7,0,4] [] Required := by
  refine priced 10003 [(256,p 0x3262d464c4a0992730839441c834618830c2),(513,p 0x3262d464c4a0992730839439c82c518828c2),(257,p 0x3262d464b4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step91904 : Forces 13 101 10 [2,1,0,0,8,5,9,6,0,7,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step91905 : Forces 13 101 10 [2,1,0,0,8,5,0,6,9,7,0,4] [] Required := by
  refine priced 42 [(3,p 0x3262d4316918b41728e612728f34618830c2),(1,p 0x64c5a888e730b1c318818c2),(1,p 0xc96b5091c318818c2)] ?_
  decide +kernel

theorem step91906 : Forces 13 101 10 [2,1,0,0,8,5,0,6,0,7,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44608 : Forces 13 101 9 [2,1,0,0,8,5,0,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step91901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91902⟩, step91903⟩, True.intro⟩, True.intro⟩, step91904⟩, True.intro⟩, step91905⟩, True.intro⟩, step91906⟩, True.intro⟩
  decide +kernel

theorem step44609 : Forces 13 101 9 [2,1,0,0,0,5,8,6,0,7,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d45ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step44610 : Forces 13 101 9 [2,1,0,0,0,5,0,6,8,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step91907 : Forces 13 101 10 [2,1,0,0,0,5,0,6,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step91908 : Forces 13 101 10 [2,1,9,0,0,5,0,6,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step155257 : Forces 13 101 11 [2,1,0,9,0,5,0,6,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155258 : Forces 13 101 11 [2,1,10,9,0,5,0,6,0,7,8,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step155259 : Forces 13 101 11 [2,1,0,9,10,5,0,6,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step155260 : Forces 13 101 11 [2,1,0,9,0,5,10,6,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step155261 : Forces 13 101 11 [2,1,0,9,0,5,0,6,10,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91909 : Forces 13 101 10 [2,1,0,9,0,5,0,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step155257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155258⟩, True.intro⟩, step155259⟩, True.intro⟩, step155260⟩, True.intro⟩, step155261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155262 : Forces 13 101 11 [2,1,0,0,9,5,0,6,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155263 : Forces 13 101 11 [2,1,10,0,9,5,0,6,0,7,8,4] [] Required := by
  refine priced 2 [(1,p 0x4a523c73982108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step155264 : Forces 13 101 11 [2,1,0,10,9,5,0,6,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step155265 : Forces 13 101 11 [2,1,0,0,9,5,10,6,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step155266 : Forces 13 101 11 [2,1,0,0,9,5,0,6,10,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step91910 : Forces 13 101 10 [2,1,0,0,9,5,0,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step155262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155263⟩, step155264⟩, True.intro⟩, True.intro⟩, step155265⟩, True.intro⟩, step155266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91911 : Forces 13 101 10 [2,1,0,0,0,5,9,6,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step91912 : Forces 13 101 10 [2,1,0,0,0,5,0,6,9,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step44611 : Forces 13 101 9 [2,1,0,0,0,5,0,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step91907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91908⟩, step91909⟩, step91910⟩, True.intro⟩, step91911⟩, True.intro⟩, step91912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19822 : Forces 13 101 8 [2,1,0,0,0,5,0,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step44605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44606⟩, step44607⟩, step44608⟩, True.intro⟩, step44609⟩, True.intro⟩, step44610⟩, True.intro⟩, step44611⟩, True.intro⟩
  decide +kernel

theorem step44612 : Forces 13 101 9 [2,1,0,0,0,5,0,6,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44613 : Forces 13 101 9 [2,1,8,0,0,5,0,6,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step91913 : Forces 13 101 10 [2,1,0,8,0,5,0,6,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step91914 : Forces 13 101 10 [2,1,9,8,0,5,0,6,0,0,7,4] [] Required := by
  refine priced 9999 [(251,p 0x1964c4a0a92731118a40c51862882942),(171,p 0x1964c4a0992731118a40c51862882942),(251,p 0x1964a4a0990730f14a40a51852882942),(164,p 0xcb24a504c839878a520528c2944),(178,p 0x32a92941320e61e2948),(105,p 0x32a92941120e61a2948),(171,p 0xcaa4a50448398314a),(181,p 0xcaa4a50447398314a),(101,p 0xca64a50447398314a),(4,p 0x324a52447398314a),(177,p 0x2e4a52447398314a),(321,p 0x12948739c294a)] ?_
  decide +kernel

theorem step91915 : Forces 13 101 10 [2,1,0,8,9,5,0,6,0,0,7,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155267 : Forces 13 101 11 [2,1,0,8,0,5,9,6,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step155268 : Forces 13 101 11 [2,1,10,8,0,5,9,6,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155269 : Forces 13 101 11 [2,1,0,8,10,5,9,6,0,0,7,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step155270 : Forces 13 101 11 [2,1,0,8,0,5,9,6,10,0,7,4] [] Required := by
  refine priced 10000 [(95,p 0xc98a48c5205a8e29462649483c718838c2),(1048,p 0x32629229481e394824418820c2),(381,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step332586 : Forces 13 101 13 [2,1,0,8,0,5,9,6,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332587 : Forces 13 101 13 [2,1,12,8,0,5,9,6,0,10,7,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step332588 : Forces 13 101 13 [2,1,0,8,12,5,9,6,0,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step332589 : Forces 13 101 13 [2,1,0,8,0,5,9,6,12,10,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step237100 : Forces 13 101 12 [2,1,0,8,0,5,9,6,0,10,7,4] [] Required := by
  refine splitGap ?_ step332586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332587⟩, True.intro⟩, step332588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155271 : Forces 13 101 11 [2,1,0,8,0,5,9,6,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step237100
  decide +kernel

theorem step91916 : Forces 13 101 10 [2,1,0,8,0,5,9,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step155267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155268⟩, True.intro⟩, step155269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155270⟩, step155271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155272 : Forces 13 101 11 [2,1,0,8,0,5,0,6,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155273 : Forces 13 101 11 [2,1,10,8,0,5,0,6,9,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155274 : Forces 13 101 11 [2,1,0,8,10,5,0,6,9,0,7,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step155275 : Forces 13 101 11 [2,1,0,8,0,5,10,6,9,0,7,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step155276 : Forces 13 101 11 [2,1,0,8,0,5,0,6,9,10,7,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step91917 : Forces 13 101 10 [2,1,0,8,0,5,0,6,9,0,7,4] [] Required := by
  refine splitGap ?_ step155272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155273⟩, True.intro⟩, step155274⟩, True.intro⟩, step155275⟩, True.intro⟩, True.intro⟩, step155276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155277 : Forces 13 101 11 [2,1,0,8,0,5,0,6,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155278 : Forces 13 101 11 [2,1,10,8,0,5,0,6,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155279 : Forces 13 101 11 [2,1,0,8,10,5,0,6,0,9,7,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155280 : Forces 13 101 11 [2,1,0,8,0,5,10,6,0,9,7,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step155281 : Forces 13 101 11 [2,1,0,8,0,5,0,6,10,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step91918 : Forces 13 101 10 [2,1,0,8,0,5,0,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step155277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155278⟩, True.intro⟩, step155279⟩, True.intro⟩, step155280⟩, True.intro⟩, step155281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44614 : Forces 13 101 9 [2,1,0,8,0,5,0,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step91913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91914⟩, True.intro⟩, step91915⟩, True.intro⟩, step91916⟩, True.intro⟩, step91917⟩, step91918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91919 : Forces 13 101 10 [2,1,0,0,8,5,0,6,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step91920 : Forces 13 101 10 [2,1,9,0,8,5,0,6,0,0,7,4] [] Required := by
  refine priced 10005 [(556,p 0x1964b4a0992730839478c41862083102),(1111,p 0xaa64a504473982108),(1666,p 0xa92948739c2108),(1111,p 0x2a4a52),(1667,p 0x5294)] ?_
  decide +kernel

theorem step91921 : Forces 13 101 10 [2,1,0,9,8,5,0,6,0,0,7,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step91922 : Forces 13 101 10 [2,1,0,0,8,5,9,6,0,0,7,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e252612929134618830c2),(555,p 0x32a92940b1c318818c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step155282 : Forces 13 101 11 [2,1,0,0,8,5,0,6,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step155283 : Forces 13 101 11 [2,1,10,0,8,5,0,6,9,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155284 : Forces 13 101 11 [2,1,0,10,8,5,0,6,9,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155285 : Forces 13 101 11 [2,1,0,0,8,5,10,6,9,0,7,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step155286 : Forces 13 101 11 [2,1,0,0,8,5,0,6,9,10,7,4] [] Required := by
  refine priced 10000 [(833,p 0x1324e610728d2c518828c2),(417,p 0x1324e610728d24418820c2)] ?_
  decide +kernel

theorem step91923 : Forces 13 101 10 [2,1,0,0,8,5,0,6,9,0,7,4] [] Required := by
  refine splitGap ?_ step155282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155283⟩, step155284⟩, True.intro⟩, True.intro⟩, step155285⟩, True.intro⟩, True.intro⟩, step155286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155287 : Forces 13 101 11 [2,1,0,0,8,5,0,6,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155288 : Forces 13 101 11 [2,1,10,0,8,5,0,6,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155289 : Forces 13 101 11 [2,1,0,10,8,5,0,6,0,9,7,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155290 : Forces 13 101 11 [2,1,0,0,8,5,10,6,0,9,7,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step155291 : Forces 13 101 11 [2,1,0,0,8,5,0,6,10,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step91924 : Forces 13 101 10 [2,1,0,0,8,5,0,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step155287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155288⟩, step155289⟩, True.intro⟩, True.intro⟩, step155290⟩, True.intro⟩, step155291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44615 : Forces 13 101 9 [2,1,0,0,8,5,0,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step91919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91920⟩, step91921⟩, True.intro⟩, True.intro⟩, step91922⟩, True.intro⟩, step91923⟩, step91924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91925 : Forces 13 101 10 [2,1,0,0,0,5,8,6,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step91926 : Forces 13 101 10 [2,1,9,0,0,5,8,6,0,0,7,4] [] Required := by
  refine priced 10002 [(1429,p 0xca64a5025271a58841842082102),(1428,p 0x5d325281a2108),(1429,p 0x55325281a2108)] ?_
  decide +kernel

theorem step155292 : Forces 13 101 11 [2,1,0,9,0,5,8,6,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step155293 : Forces 13 101 11 [2,1,10,9,0,5,8,6,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155294 : Forces 13 101 11 [2,1,0,9,10,5,8,6,0,0,7,4] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step155295 : Forces 13 101 11 [2,1,0,9,0,5,8,6,10,0,7,4] [] Required := by
  refine priced 10000 [(95,p 0xc98a48c5205a8e29462649483c718838c2),(1048,p 0x32629229481e394824418820c2),(381,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step332590 : Forces 13 101 13 [2,1,0,9,0,5,8,6,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332591 : Forces 13 101 13 [2,1,12,9,0,5,8,6,0,10,7,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step332592 : Forces 13 101 13 [2,1,0,9,12,5,8,6,0,10,7,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step332593 : Forces 13 101 13 [2,1,0,9,0,5,8,6,12,10,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step237101 : Forces 13 101 12 [2,1,0,9,0,5,8,6,0,10,7,4] [] Required := by
  refine splitGap ?_ step332590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332591⟩, True.intro⟩, step332592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155296 : Forces 13 101 11 [2,1,0,9,0,5,8,6,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step237101
  decide +kernel

theorem step91927 : Forces 13 101 10 [2,1,0,9,0,5,8,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step155292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155293⟩, True.intro⟩, step155294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155295⟩, step155296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91928 : Forces 13 101 10 [2,1,0,0,9,5,8,6,0,0,7,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step91929 : Forces 13 101 10 [2,1,0,0,0,5,8,6,9,0,7,4] [] Required := by
  refine priced 10000 [(155,p 0x19314918a40c51c628c5d334618830c2),(310,p 0x64c524529044f24418820c2),(543,p 0x3262923cd24418820c2),(310,p 0x325a923cd24418820c2),(387,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step155297 : Forces 13 101 11 [2,1,0,0,0,5,8,6,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step155298 : Forces 13 101 11 [2,1,10,0,0,5,8,6,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332594 : Forces 13 101 13 [2,1,0,10,0,5,8,6,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332595 : Forces 13 101 13 [2,1,12,10,0,5,8,6,0,9,7,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step443210 : Forces 13 101 16 [2,1,0,10,12,5,8,6,0,9,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443211 : Forces 13 101 16 [2,1,15,10,12,5,8,6,0,9,7,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step443212 : Forces 13 101 16 [2,1,0,10,12,5,8,6,15,9,7,4] [] Required := by
  refine collision 3 7 8 12 35 ?_
  decide +kernel

theorem step428989 : Forces 13 101 15 [2,1,0,10,12,5,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step443210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395754 : Forces 13 101 14 [2,1,0,10,12,5,8,6,0,9,7,4] [] Required := by
  refine advance 6 8 ?_ step428989
  decide +kernel

theorem step332596 : Forces 13 101 13 [2,1,0,10,12,5,8,6,0,9,7,4] [] Required := by
  refine advance 5 7 ?_ step395754
  decide +kernel

theorem step332597 : Forces 13 101 13 [2,1,0,10,0,5,8,6,12,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step237102 : Forces 13 101 12 [2,1,0,10,0,5,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step332594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332595⟩, True.intro⟩, step332596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155299 : Forces 13 101 11 [2,1,0,10,0,5,8,6,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step237102
  decide +kernel

theorem step155300 : Forces 13 101 11 [2,1,0,0,10,5,8,6,0,9,7,4] [] Required := by
  refine priced 10006 [(139,p 0x64c4a0624e292612929134618830c2),(417,p 0x326250292712931134618830c2),(1111,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step155301 : Forces 13 101 11 [2,1,0,0,0,5,8,6,10,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step91930 : Forces 13 101 10 [2,1,0,0,0,5,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step155297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155298⟩, step155299⟩, step155300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44616 : Forces 13 101 9 [2,1,0,0,0,5,8,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step91925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91926⟩, step91927⟩, step91928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91929⟩, step91930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91931 : Forces 13 101 10 [2,1,0,0,0,5,0,6,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step91932 : Forces 13 101 10 [2,1,9,0,0,5,0,6,8,0,7,4] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step91933 : Forces 13 101 10 [2,1,0,9,0,5,0,6,8,0,7,4] [] Required := by
  refine priced 102 [(1,p 0x19314918a41528e626414834618830c2),(4,p 0x19314918a41524e622394834618830c2),(2,p 0x19314916a41324e61e314824418820c2),(5,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step91934 : Forces 13 101 10 [2,1,0,0,9,5,0,6,8,0,7,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step91935 : Forces 13 101 10 [2,1,0,0,0,5,9,6,8,0,7,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step91936 : Forces 13 101 10 [2,1,0,0,0,5,0,6,8,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44617 : Forces 13 101 9 [2,1,0,0,0,5,0,6,8,0,7,4] [] Required := by
  refine splitGap ?_ step91931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91932⟩, step91933⟩, step91934⟩, True.intro⟩, step91935⟩, True.intro⟩, True.intro⟩, step91936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91937 : Forces 13 101 10 [2,1,0,0,0,5,0,6,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step91938 : Forces 13 101 10 [2,1,9,0,0,5,0,6,0,8,7,4] [] Required := by
  refine priced 5 [(1,p 0x54a4a0890730d2c420c2104),(1,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step155302 : Forces 13 101 11 [2,1,0,9,0,5,0,6,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155303 : Forces 13 101 11 [2,1,10,9,0,5,0,6,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155304 : Forces 13 101 11 [2,1,0,9,10,5,0,6,0,8,7,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step155305 : Forces 13 101 11 [2,1,0,9,0,5,10,6,0,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step155306 : Forces 13 101 11 [2,1,0,9,0,5,0,6,10,8,7,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step91939 : Forces 13 101 10 [2,1,0,9,0,5,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step155302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155303⟩, True.intro⟩, step155304⟩, True.intro⟩, step155305⟩, True.intro⟩, step155306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155307 : Forces 13 101 11 [2,1,0,0,9,5,0,6,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155308 : Forces 13 101 11 [2,1,10,0,9,5,0,6,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155309 : Forces 13 101 11 [2,1,0,10,9,5,0,6,0,8,7,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step155310 : Forces 13 101 11 [2,1,0,0,9,5,10,6,0,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step155311 : Forces 13 101 11 [2,1,0,0,9,5,0,6,10,8,7,4] [] Required := by
  refine priced 10000 [(833,p 0x1324e610728d2c518828c2),(417,p 0x1324e610728d24418820c2)] ?_
  decide +kernel

theorem step91940 : Forces 13 101 10 [2,1,0,0,9,5,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step155307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155308⟩, step155309⟩, True.intro⟩, True.intro⟩, step155310⟩, True.intro⟩, step155311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91941 : Forces 13 101 10 [2,1,0,0,0,5,9,6,0,8,7,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step91942 : Forces 13 101 10 [2,1,0,0,0,5,0,6,9,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step44618 : Forces 13 101 9 [2,1,0,0,0,5,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step91937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91938⟩, step91939⟩, step91940⟩, True.intro⟩, step91941⟩, True.intro⟩, step91942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19823 : Forces 13 101 8 [2,1,0,0,0,5,0,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step44612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44613⟩, step44614⟩, step44615⟩, True.intro⟩, step44616⟩, True.intro⟩, step44617⟩, step44618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8998 : Forces 13 101 7 [2,1,0,0,0,5,0,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step19816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19817⟩, step19818⟩, step19819⟩, True.intro⟩, step19820⟩, True.intro⟩, step19821⟩, step19822⟩, step19823⟩, True.intro⟩
  decide +kernel

end Pure13L101
